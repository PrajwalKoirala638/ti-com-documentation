"""Download every TI.com amplifier data sheet PDF into the PDFs/ directory.

Setup:
    pip install playwright
    playwright install chromium

Run:
    python main.py
"""

import hashlib  # Hashing, for stable filename suffixes.
import json  # Writes Chromium's preference file as JSON.
import logging  # Console logging.
import re  # Regular expressions for URLs and filenames.
import sys  # Console output stream and exit codes.
import tempfile  # Temporary browser profile directory.
import time  # Deadlines and retry delays.
from pathlib import Path  # Object-oriented file paths.
from urllib.parse import unquote, urljoin, urlsplit, urlunsplit  # URL decoding, joining, splitting and rebuilding.

from playwright.sync_api import BrowserContext, Download, Page, sync_playwright  # Playwright types and the synchronous entry point.
from playwright.sync_api import Error as PlaywrightError  # Base Playwright error, renamed for clarity.
from playwright.sync_api import TimeoutError as PlaywrightTimeoutError  # Playwright timeout error, renamed to avoid clashing with the built-in.

# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------
START_PAGE_URL = "https://www.ti.com/technical-documents/techdoc"  # Search form page.
PRODUCT_GROUP_VALUE = "57"  # Amplifiers
DOCUMENT_CATEGORY_VALUE = "2"  # Data sheet

SEARCH_RESULTS_URL = (  # Start of the results URL built from several parts.
    "https://www.ti.com/technical-documents/techdoc/results"  # Results page address.
    f"?viewType=mostuseful&rootFamilyId={PRODUCT_GROUP_VALUE}"  # View type and product family.
    f"&familyId={PRODUCT_GROUP_VALUE}&docCategoryId={DOCUMENT_CATEGORY_VALUE}"  # Family and document category.
)  # End of the results URL.
ALL_RESULTS_URL = SEARCH_RESULTS_URL + "&litCount=all"  # Same search, showing every result.

# Matches /lit/ document links; the exact URLs are filtered again in Python.
DOCUMENT_LINK_SELECTOR = 'a[href*="/lit/"]'  # CSS selector for candidate document links.

DOWNLOAD_DIRECTORY = Path("PDFs")  # Folder where PDFs are saved.
# A visible window is the default because bot protection often rejects headless browsers.
RUN_HEADLESS = False  # False shows the browser window.
PAGE_TIMEOUT_MILLISECONDS = 90_000  # Maximum wait for each page action (90 seconds).
RESULTS_TIMEOUT_SECONDS = 180  # Maximum wait for all results to load.
MAXIMUM_ATTEMPTS = 3  # Attempts per document.

logger = logging.getLogger("ti_documentation_scraper")  # Named logger for this application.


class PermanentDocumentError(Exception):  # Custom error that is never retried.
    """A failure that retrying cannot fix, such as a missing document."""


def configure_logging() -> None:  # Set up logging once at startup.
    """Send all DEBUG logs to the console only."""
    logging.basicConfig(  # Configure the root logger.
        level=logging.DEBUG,  # Record everything from DEBUG upward.
        format="%(asctime)s - %(levelname)s - %(funcName)s - %(message)s",  # Time, level, function name and message.
        stream=sys.stdout,  # Print to the console; no log files.
    )  # End of the logging configuration.


# ---------------------------------------------------------------------------
# Browser setup
# ---------------------------------------------------------------------------
def create_browser_context(playwright, profile_directory: Path) -> BrowserContext:  # Build the browser session.
    """Launch Chromium so that PDFs are downloaded instead of shown in its viewer."""
    # Chromium only reads this preference from a profile, so create a temporary one.
    preferences_directory = profile_directory / "Default"  # Chromium's default profile folder.
    preferences_directory.mkdir(parents=True, exist_ok=True)  # Create it, including parent folders.
    preferences = {"plugins": {"always_open_pdf_externally": True}}  # Download PDFs instead of previewing them.
    (preferences_directory / "Preferences").write_text(json.dumps(preferences), encoding="utf-8")  # Save the preference inside the temporary profile.

    logger.info("Launching Chromium (headless=%s)", RUN_HEADLESS)  # Log the launch and window mode.
    browser_context = playwright.chromium.launch_persistent_context(  # Start Chromium with that profile.
        user_data_dir=str(profile_directory),  # Profile location.
        headless=RUN_HEADLESS,  # Show or hide the window.
        accept_downloads=True,  # Allow Playwright to capture downloads.
    )  # End of the launch call.
    browser_context.set_default_timeout(PAGE_TIMEOUT_MILLISECONDS)  # Default timeout for page actions.
    browser_context.set_default_navigation_timeout(PAGE_TIMEOUT_MILLISECONDS)  # Default timeout for navigations.

    # Record every top-level navigation, including redirects made by JavaScript.
    def log_page_navigations(page: Page) -> None:  # Attach URL logging to a new page.
        page.on(  # Subscribe to a page event.
            "framenavigated",  # Fires whenever a frame changes URL.
            lambda frame: logger.debug("URL changed: %s", frame.url)  # Log the new URL...
            if frame == page.main_frame  # ...only for the main page, not iframes.
            else None,  # Do nothing for other frames.
        )  # End of the event subscription.

    browser_context.on("page", log_page_navigations)  # Run the function for every new page.
    return browser_context  # Hand the ready browser to the caller.


def wait_for_page_to_settle(page: Page) -> None:  # Shared page-loading wait.
    """Wait for the load event, then briefly for network activity to stop."""
    logger.debug("Waiting for page to finish loading: %s", page.url)  # Log which page is loading.
    page.wait_for_load_state("load")  # Wait for the browser's load event.
    try:  # The next wait is allowed to time out.
        # Analytics scripts can keep the network busy forever, so this is optional.
        page.wait_for_load_state("networkidle", timeout=15_000)  # Wait up to 15 seconds for a quiet network.
    except PlaywrightTimeoutError:  # The network stayed busy.
        logger.debug("Network never became idle; continuing")  # Note it and carry on.


# ---------------------------------------------------------------------------
# Search form
# ---------------------------------------------------------------------------
def select_dropdown_value(page: Page, selector: str, value: str) -> None:  # Choose one dropdown option.
    """Select a value, even if TI hides the native <select> behind a custom widget."""
    dropdown = page.locator(selector)  # Reference to the dropdown element.
    dropdown.wait_for(state="attached")  # Wait until it exists, even if hidden.

    # Wait until the dropdown is enabled and its wanted option has been loaded.
    page.wait_for_function(  # Run a JavaScript check until it returns true.
        """([selector, value]) => {  // Receive the selector and wanted value.
            const dropdown = document.querySelector(selector);  // Find the dropdown.
            return dropdown && !dropdown.disabled  // It must exist and be enabled...
                && Array.from(dropdown.options).some(option => option.value === value);  // ...and contain the wanted option.
        }  // End of the check.
        """,  # End of the JavaScript string.
        arg=[selector, value],  # Pass the selector and value into the check.
    )  # End of the wait.

    logger.info("Selecting value %s in %s", value, selector)  # Log the selection.
    if dropdown.is_visible():  # Is the native dropdown visible?
        dropdown.select_option(value=value)  # Yes: select it the normal way.
    else:  # No: a custom widget is covering it.
        # Set the value directly and fire the events the page listens for.
        logger.debug("%s is hidden; setting it with JavaScript", selector)  # Log the JavaScript fallback.
        dropdown.evaluate(  # Run JavaScript on the dropdown.
            """(element, value) => {  // Receive the dropdown and value.
                for (const option of element.options) {  // Look at every option.
                    option.selected = option.value === value;  // Select only the matching one.
                }  // End of the loop.
                element.dispatchEvent(new Event('input', { bubbles: true }));  // Announce new input.
                element.dispatchEvent(new Event('change', { bubbles: true }));  // Trigger the page's change handlers.
            }  // End of the script.
            """,  # End of the JavaScript string.
            value,  # The value passed to the script.
        )  # End of the script call.
    logger.debug("Selected value is now %s", dropdown.input_value())  # Confirm what is now selected.


def open_all_search_results(page: Page) -> None:  # Perform the search and show all results.
    """Fill in the search form, search, and show every result.

    If the form or a button changes, fall back to the known results URL.
    """
    try:  # Try the normal clicking route first.
        logger.info("Navigating to %s", START_PAGE_URL)  # Log the navigation.
        page.goto(START_PAGE_URL, wait_until="domcontentloaded")  # Open the search form.
        wait_for_page_to_settle(page)  # Let the page finish loading.

        select_dropdown_value(page, "#productsList", PRODUCT_GROUP_VALUE)  # Choose Amplifiers.
        select_dropdown_value(page, "#docCategoryIdList", DOCUMENT_CATEGORY_VALUE)  # Choose Data sheet.

        # Limit the search to the document form, not the site-wide header search.
        search_form = page.locator("form").filter(has=page.locator("#productsList"))  # Find the form that contains the product list.
        search_button = search_form.locator(  # Find the Search button inside it.
            'input[type="submit"], input[value="Search"], button:has-text("Search"), '  # Possible input or button forms of it.
            'a:has-text("Search")'  # Possible link form of it.
        ).first  # Take the first match.
        logger.info("Clicking the Search button")  # Log the click.
        search_button.click()  # Submit the search.
        page.wait_for_url("**/techdoc/results**")  # Wait for the results address.
        wait_for_page_to_settle(page)  # Let the results load.

        view_all_link = page.locator('a[href*="viewAllResults"]').first  # Find the View All Results link.
        logger.info("Clicking View All Results")  # Log the click.
        view_all_link.click()  # Show every result.
        page.wait_for_url(re.compile(r"litCount=all"))  # Wait until the URL contains litCount=all.
    except PlaywrightError:  # Something in the form route failed.
        logger.warning("Form interaction failed; opening the results URL directly", exc_info=True)  # Log the reason with its traceback.
        page.goto(ALL_RESULTS_URL, wait_until="domcontentloaded")  # Open the full results URL directly.

    wait_for_page_to_settle(page)  # Let the final page load.
    logger.info("Results page URL: %s", page.url)  # Log the final address.


def wait_for_results_to_stop_growing(page: Page) -> None:  # Wait for the whole result list.
    """Wait until the number of document links is stable across several checks."""
    links = page.locator(DOCUMENT_LINK_SELECTOR)  # All candidate document links.
    links.first.wait_for(state="attached")  # Wait for at least one link.

    deadline = time.monotonic() + RESULTS_TIMEOUT_SECONDS  # Latest time to keep waiting.
    previous_count = -1  # No earlier count yet.
    unchanged_checks = 0  # Consecutive checks with no change.
    while unchanged_checks < 5:  # Stop after five unchanged checks.
        if time.monotonic() > deadline:  # Has the time limit passed?
            logger.warning("Results were still changing at the timeout; using what is loaded")  # Warn that the list may be incomplete.
            return  # Use what has loaded.
        current_count = links.count()  # Count the links now.
        unchanged_checks = unchanged_checks + 1 if current_count == previous_count else 0  # Increase the streak, or reset it on change.
        previous_count = current_count  # Remember this count.
        logger.debug("Document links loaded so far: %d", current_count)  # Log progress.
        page.wait_for_timeout(2_000)  # Pause two seconds before checking again.


def extract_document_urls(page: Page) -> list[str]:  # Collect document links.
    """Return every unique TI PDF document URL on the results page, in order."""
    raw_links = page.locator(DOCUMENT_LINK_SELECTOR).evaluate_all(  # Read from every matching link...
        "elements => elements.map(element => element.getAttribute('href'))"  # ...its raw href attribute.
    )  # End of the extraction call.

    unique_urls: dict[str, None] = {}  # A dictionary keeps insertion order.
    for raw_link in raw_links:  # Examine each link.
        absolute_url = urljoin(page.url, raw_link.strip())  # Also handles //www.ti.com/...
        parts = urlsplit(absolute_url)  # Split into host, path and query.
        if not (parts.hostname == "ti.com" or (parts.hostname or "").endswith(".ti.com")):  # Is it outside ti.com?
            continue  # Skip other websites.
        if not (parts.path.startswith(("/lit/pdf/", "/lit/gpn/")) or  # Is it neither a /lit/ document address...
                (parts.path.startswith("/lit/") and parts.path.lower().endswith(".pdf"))):  # ...nor a /lit/ PDF file?
            continue  # Skip non-PDF links.

        document_url = urlunsplit(("https", parts.netloc, parts.path, parts.query, ""))  # Force HTTPS and drop the fragment.
        if document_url in unique_urls:  # Seen before?
            logger.debug("Duplicate link ignored: %s", document_url)  # Log the duplicate.
            continue  # Move to the next link.
        unique_urls[document_url] = None  # Remember the new URL.
        logger.debug("Extracted document URL: %s", document_url)  # Log it.

    logger.info("Found %d unique documents", len(unique_urls))  # Log the total.
    return list(unique_urls)  # Return the URLs in page order.


# ---------------------------------------------------------------------------
# Filenames
# ---------------------------------------------------------------------------
def remove_query_string(url: str) -> str:  # Strip the query from a URL.
    """Drop everything from '?' onward."""
    parts = urlsplit(url)  # Split the URL into parts.
    return urlunsplit((parts.scheme, parts.netloc, parts.path, "", ""))  # Rebuild without query or fragment.


def build_normalized_filename(resolved_url: str) -> str:  # Turn a URL into a safe filename.
    """Create a name using only a-z, 0-9 and single underscores, ending in .pdf."""
    original_name = unquote(urlsplit(resolved_url).path.rstrip("/").split("/")[-1]).lower()  # Take the last path part, decoded and lowercase.
    stem = original_name.removesuffix(".pdf")  # Remove the extension for cleaning.
    stem = re.sub(r"[^a-z0-9]+", "_", stem).strip("_")  # Replace unsupported runs with one underscore and trim the ends.
    if not stem:  # Did cleaning leave nothing?
        stem = "document_" + hashlib.sha256(resolved_url.encode()).hexdigest()[:12]  # Use a hash-based name instead.
    filename = f"{stem}.pdf"  # Add the extension back.
    logger.debug("Normalized filename: %s -> %s", original_name, filename)  # Log the conversion.
    return filename  # Return the safe name.


def choose_unique_filename(resolved_url: str, claimed_filenames: dict[str, str]) -> str:  # Prevent two URLs sharing one file.
    """Add a stable hash suffix if a different URL already claimed the name this run."""
    filename = build_normalized_filename(resolved_url)  # Start with the normal name.
    if claimed_filenames.get(filename, resolved_url) != resolved_url:  # Did a different URL already claim it?
        suffix = hashlib.sha256(resolved_url.encode()).hexdigest()[:8]  # Short hash of this URL.
        filename = f"{filename.removesuffix('.pdf')}_{suffix}.pdf"  # Append the hash to the name.
        logger.warning("Filename collision; using %s", filename)  # Log the collision.
    claimed_filenames[filename] = resolved_url  # Record who owns this name.
    return filename  # Return the final name.


# ---------------------------------------------------------------------------
# Downloading
# ---------------------------------------------------------------------------
def start_pdf_download(page: Page, document_url: str) -> Download:  # Begin a download from a document link.
    """Navigate to a document link and follow redirects until the PDF download begins."""
    with page.expect_download(timeout=PAGE_TIMEOUT_MILLISECONDS) as download_information:  # Listen for a download while navigating.
        logger.info("Navigating to %s", document_url)  # Log the navigation.
        try:  # Navigation may "fail" when a download starts.
            response = page.goto(document_url, wait_until="commit")  # Open the link and return once the server responds.
            if response is not None:  # A response is available.
                logger.debug("HTTP %d from %s", response.status, response.url)  # Log status and address.
                if response.status in (404, 410):  # Is the document missing?
                    raise PermanentDocumentError(f"HTTP {response.status}")  # Give up without retrying.
                if response.status >= 400:  # Any other HTTP error?
                    raise PlaywrightError(f"HTTP {response.status} for {response.url}")  # Raise it so it can be retried.
        except PlaywrightError as error:  # Inspect navigation errors.
            # Chromium reports a navigation that turns into a download as an "error".
            message = str(error)  # Get the error text.
            if "Download is starting" not in message and "interrupted by another" not in message:  # Is this a real failure?
                raise  # Yes: pass it to the caller.
    return download_information.value  # Return the captured download.


def save_download(download: Download, destination: Path) -> None:  # Write a download safely to disk.
    """Save to a temporary name, verify it is a PDF, then rename it into place."""
    partial_file = destination.with_suffix(".part")  # Temporary filename while saving.
    try:  # Ensure cleanup happens.
        download.save_as(partial_file)  # Save the downloaded file.
        with partial_file.open("rb") as downloaded_file:  # Open it to inspect the content.
            if downloaded_file.read(5) != b"%PDF-":  # Real PDFs start with %PDF-.
                raise PlaywrightError("The downloaded file is not a valid PDF")  # Reject anything else.
        partial_file.replace(destination)  # Move the verified file to its final name.
    finally:  # Runs on success and failure.
        partial_file.unlink(missing_ok=True)  # Never leave incomplete files behind.


def process_document(browser_context: BrowserContext, document_url: str,  # Handle one document from start to finish.
                     claimed_filenames: dict[str, str]) -> str:  # Filenames already used during this run.
    """Resolve and download one document. Returns 'downloaded', 'skipped' or 'failed'."""
    for attempt in range(1, MAXIMUM_ATTEMPTS + 1):  # Try up to the attempt limit.
        page = None  # No page open yet.
        try:  # Catch failures for this attempt.
            page = browser_context.new_page()  # Use a fresh tab.
            download = start_pdf_download(page, document_url)  # Follow redirects to the download.

            resolved_url = remove_query_string(download.url)  # Final PDF address without its query.
            logger.info("Resolved PDF URL: %s", download.url)  # Log the full resolved address.
            filename = choose_unique_filename(resolved_url, claimed_filenames)  # Pick the local name.
            destination = DOWNLOAD_DIRECTORY / filename  # Build the full save path.

            if destination.exists() and destination.stat().st_size > 0:  # Already saved and not empty?
                logger.info("Skipping, already downloaded: %s", destination)  # Log the skip.
                download.cancel()  # Stop the unneeded download.
                return "skipped"  # Report it as skipped.

            logger.info("Download attempt %d: %s", attempt, destination)  # Log the attempt.
            save_download(download, destination)  # Save and verify the PDF.
            logger.info("Downloaded %s (%d bytes)", destination, destination.stat().st_size)  # Log success and size.
            return "downloaded"  # Report success.
        except PermanentDocumentError as error:  # Permanent failure.
            logger.error("Not retrying %s: %s", document_url, error)  # Log why.
            break  # Stop retrying.
        except (PlaywrightError, OSError):  # Temporary browser or file error.
            logger.warning("Attempt %d/%d failed for %s", attempt, MAXIMUM_ATTEMPTS,  # Log the attempt that failed...
                           document_url, exc_info=True)  # ...with the URL and traceback.
            if attempt < MAXIMUM_ATTEMPTS:  # Any attempts left?
                time.sleep(5 * attempt)  # Back off before retrying a transient failure.
        finally:  # Always runs after an attempt.
            if page is not None:  # Was a tab opened?
                try:  # Closing can itself fail.
                    page.close()  # Close the tab.
                except PlaywrightError:  # It could not be closed.
                    logger.debug("Page was already closed", exc_info=True)  # Note it and continue.
    return "failed"  # All attempts failed.


# ---------------------------------------------------------------------------
# Application
# ---------------------------------------------------------------------------
def run_scraper() -> int:  # Run the complete workflow.
    """Run the whole workflow and return the process exit code."""
    DOWNLOAD_DIRECTORY.mkdir(parents=True, exist_ok=True)  # Create PDFs/ if needed.
    summary = {"downloaded": 0, "skipped": 0, "failed": 0}  # Counters for the final report.
    failed_urls: list[str] = []  # URLs that could not be downloaded.

    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as profile_directory:  # Profile folder, deleted afterwards.
        with sync_playwright() as playwright:  # Start Playwright.
            browser_context = create_browser_context(playwright, Path(profile_directory))  # Launch Chromium.
            try:  # Ensure the browser gets closed.
                results_page = browser_context.new_page()  # Tab for the search.
                open_all_search_results(results_page)  # Search and show all results.
                wait_for_results_to_stop_growing(results_page)  # Wait for the list to finish loading.
                document_urls = extract_document_urls(results_page)  # Gather the document URLs.
                results_page.close()  # Close the search tab.

                if not document_urls:  # Nothing found?
                    logger.error("No documents found; the page may have changed or blocked us")  # Explain the likely cause.
                    return 1  # Exit with a failure code.

                claimed_filenames: dict[str, str] = {}  # Tracks filename ownership.
                for number, document_url in enumerate(document_urls, start=1):  # Go through documents, counting from 1.
                    logger.info("Document %d of %d", number, len(document_urls))  # Log progress.
                    outcome = process_document(browser_context, document_url, claimed_filenames)  # Download or skip this document.
                    summary[outcome] += 1  # Update the matching counter.
                    if outcome == "failed":  # Did it fail?
                        failed_urls.append(document_url)  # Remember it for the report.
            finally:  # Runs even after an error.
                logger.info("Closing Chromium")  # Log the shutdown.
                browser_context.close()  # Close Chromium.

    logger.info("Summary: %s", summary)  # Print the totals.
    for failed_url in failed_urls:  # Go through the failures.
        logger.error("Failed document: %s", failed_url)  # List each one.
    return 1 if failed_urls else 0  # Exit code 1 if anything failed.


def main() -> None:  # Program entry point.
    configure_logging()  # Set up logging first.
    logger.info("Scraper starting")  # Log startup.
    exit_code = 1  # Assume failure until proven otherwise.
    try:  # Catch anything unexpected.
        exit_code = run_scraper()  # Run the scraper.
    except KeyboardInterrupt:  # User pressed Ctrl+C.
        logger.warning("Interrupted by user")  # Log the interruption.
        exit_code = 130  # Conventional code for Ctrl+C.
    except Exception:  # Any other error.
        logger.exception("Scraper stopped because of an unexpected error")  # Log it with its traceback.
    finally:  # Always runs.
        logger.info("Scraper finished with exit code %d", exit_code)  # Log shutdown and exit code.
    sys.exit(exit_code)  # End the process with that code.


if __name__ == "__main__":  # True when this file is run directly.
    main()  # Start the program.
