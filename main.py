"""Download PDFs for every TI.com product group and document type.

Run:
    python main.py

Run it again to resume. Searches and links older than REFRESH_AFTER_DAYS are
checked again, so a monthly run picks up new documents and revisions.
"""

import hashlib  # Computes SHA-256 checksums so each saved file can be identified.
import json  # Writes the Chromium preference file, which is JSON.
import logging  # Prints progress and errors to the console.
import mimetypes  # Guesses a file's content type from its name.
import re  # Pattern matching for addresses and filenames.
import sqlite3  # The built-in database that stores all progress.
import sys  # Gives access to console output and the process exit code.
import tempfile  # Creates throwaway folders for the browser profile.
import time  # Used for timestamps, deadlines and retry pauses.
from contextlib import (
    contextmanager,
)  # Turns a function into a "with" block, used for transactions.
from datetime import datetime  # Reads the text timestamps found in an older database.
from enum import (
    IntEnum,
)  # Named numbers, so statuses take little space but stay readable.
from pathlib import Path  # File and folder paths that work on any operating system.
from urllib.parse import (
    unquote,
    urljoin,
    urlsplit,
    urlunsplit,
)  # Splits, joins and decodes web addresses.

from playwright.sync_api import (
    Download,
    Page,
    sync_playwright,
)  # The browser types and the function that starts Playwright.
from playwright.sync_api import (
    Error as PlaywrightError,
)  # Playwright's general error, renamed so its source is clear.
from playwright.sync_api import (
    TimeoutError as PlaywrightTimeoutError,
)  # Playwright's timeout error, renamed to avoid Python's own TimeoutError.

SCRIPT_DIRECTORY = (
    Path(__file__).resolve().parent
)  # The folder holding this script, so it can be run from anywhere.
START_PAGE_URL = "https://www.ti.com/technical-documents/techdoc"  # The TI page that contains the search form.
RESULTS_URL_TEMPLATE = (
    START_PAGE_URL
    + "/results?viewType=mostuseful&rootFamilyId={0}&familyId={0}&docCategoryId={1}&litCount=all"
)  # Address of the complete results, used when the View All link is unavailable.
STORED_URL_PREFIX = "https://www.ti.com"  # Common start of TI addresses, removed before saving to shrink the database.
ALLOWED_DOMAIN = "ti.com"  # Links outside this domain are ignored.
DOCUMENT_URL_SCHEME = "https"  # Extracted links are always converted to HTTPS.
DOCUMENT_LINK_SELECTOR = (
    'a[href*="/lit/"]'  # Finds every link that points into TI's literature section.
)
DATABASE_PATH = (
    SCRIPT_DIRECTORY / "ti_techdoc_catalog.sqlite3"
)  # The one database file that holds all progress.
DOWNLOAD_DIRECTORY = (
    SCRIPT_DIRECTORY / "PDFs"
)  # All PDF files are saved in this folder.
RUN_HEADLESS = False  # False shows the browser; TI may reject a hidden one.
PAGE_TIMEOUT_MILLISECONDS = (
    90_000  # Longest wait for an ordinary page action (90 seconds).
)
DOWNLOAD_TIMEOUT_MILLISECONDS = 60_000  # Longest wait for a download to begin.
FIRST_RESULT_TIMEOUT_MILLISECONDS = (
    30_000  # If no link appears in this time, the search has no results.
)
RESULTS_TIMEOUT_SECONDS = 180  # Longest wait for a large result list to finish loading.
MAXIMUM_ATTEMPTS = 3  # How many times a failing page or document is tried.
MAXIMUM_CONSECUTIVE_FAILURES = (
    15  # This many failures in a row means something is badly wrong, so stop.
)
MAXIMUM_ERROR_LENGTH = 200  # Error messages are cut to this length to save space.
REFRESH_AFTER_DAYS = (
    28  # Searches and links older than this are checked again, about monthly.
)
DATABASE_VERSION = 2  # Version number of the database layout, stored inside the file.


class DownloadStatus(IntEnum):  # The possible states of one document link.
    DISCOVERED = 0  # Seen on a results page but not processed yet.
    DOWNLOADED = 1  # The PDF is saved on disk.
    SKIPPED_NON_PDF = 2  # The link is a ZIP, web page or other non-PDF asset.
    SKIPPED_DUPLICATE = 3  # Another link already saved this exact file.
    FAILED = 4  # A temporary problem; it will be tried again.
    UNAVAILABLE = 5  # The website says it no longer exists.


class CombinationStatus(
    IntEnum
):  # The possible states of one product group and document type search.
    PENDING = 0  # Not started.
    IN_PROGRESS = 1  # Started; a run stopped here will redo it.
    COMPLETED = 2  # Every document was handled.
    EMPTY = 3  # The search returned nothing.
    FAILED = 4  # Something failed, so the next run repeats it.


TABLE_STATEMENTS = [  # The SQL that builds the database, run one statement at a time.
    "CREATE TABLE IF NOT EXISTS product_groups (root_family_id INTEGER PRIMARY KEY, product_group_name TEXT NOT NULL)",  # Maps each product group number to its name.
    "CREATE TABLE IF NOT EXISTS document_types (doc_category_id INTEGER PRIMARY KEY, document_type_name TEXT NOT NULL)",  # Maps each document type number to its name.
    """CREATE TABLE IF NOT EXISTS combination_runs (  -- One row of progress for each search.
        root_family_id INTEGER NOT NULL REFERENCES product_groups,  -- Product group; must exist in product_groups.
        doc_category_id INTEGER NOT NULL REFERENCES document_types,  -- Document type; must exist in document_types.
        status INTEGER NOT NULL CHECK (status BETWEEN 0 AND 4),  -- A CombinationStatus number; other values are rejected.
        total_links_found INTEGER NOT NULL DEFAULT 0,  -- How many links the search returned.
        last_updated_at INTEGER NOT NULL,  -- Seconds since 1970; decides when to search again.
        PRIMARY KEY (root_family_id, doc_category_id)) WITHOUT ROWID""",  # One row per pair, stored without a hidden extra key to save space.
    """CREATE TABLE IF NOT EXISTS documents (  -- One row for each unique link.
        document_id INTEGER PRIMARY KEY,  -- Small number that other tables use instead of the long address.
        extracted_url TEXT NOT NULL UNIQUE,  -- The link from the results page; UNIQUE stops repeats.
        resolved_pdf_url TEXT,  -- Where the link finally led, without the query string.
        normalized_filename TEXT UNIQUE,  -- Name inside PDFs/; UNIQUE stops two files sharing it.
        content_type TEXT,  -- Recorded for non-PDF files only.
        file_size_bytes INTEGER,  -- Used to notice a truncated or replaced file.
        sha256_checksum BLOB,  -- Checksum stored as 32 raw bytes instead of 64 characters.
        download_status INTEGER NOT NULL CHECK (download_status BETWEEN 0 AND 5),  -- A DownloadStatus number; other values are rejected.
        error_message TEXT,  -- Short description of the last problem.
        updated_at INTEGER NOT NULL)""",  # Seconds since 1970; decides when to check the link again.
    """CREATE TABLE IF NOT EXISTS document_categories_map (  -- Records every search in which each document appeared.
        document_id INTEGER NOT NULL REFERENCES documents ON DELETE CASCADE,  -- The document; its rows are removed if it is deleted.
        root_family_id INTEGER NOT NULL REFERENCES product_groups,  -- The product group it appeared under.
        doc_category_id INTEGER NOT NULL REFERENCES document_types,  -- The document type it appeared under.
        PRIMARY KEY (document_id, root_family_id, doc_category_id)) WITHOUT ROWID""",  # The three values together are unique, so nothing is recorded twice.
    "CREATE INDEX IF NOT EXISTS documents_by_resolved_url ON documents(resolved_pdf_url) WHERE resolved_pdf_url IS NOT NULL",  # Speeds up finding links that lead to the same file.
]  # End of the table statements.

logger = logging.getLogger(
    "ti_catalog_scraper"
)  # The logger used by every function in this script.


class TooManyFailures(Exception):  # Error that ends the whole run early.
    """Raised when continuing is pointless."""


class PermanentDocumentError(
    Exception
):  # Error for a document that retrying cannot recover.
    """The document no longer exists."""


class BrowserSession:  # Looks after the browser so one crash does not ruin the run.
    """Owns Chromium and replaces it if it crashes or is closed."""

    def __init__(
        self, playwright
    ) -> None:  # Called when the session object is created.
        self.playwright = (
            playwright  # Keeps the Playwright object needed to start browsers.
        )
        self.context = None  # No browser has been started yet.
        self.profile_directory = None  # No temporary profile exists yet.

    def launch(self) -> None:  # Starts a new Chromium browser.
        self.profile_directory = tempfile.TemporaryDirectory(
            ignore_cleanup_errors=True
        )  # A fresh profile folder, so a crashed profile is never reused.
        preferences_directory = (
            Path(self.profile_directory.name) / "Default"
        )  # Chromium reads its settings from the "Default" subfolder.
        preferences_directory.mkdir()  # Create that subfolder.
        preferences = {
            "plugins": {"always_open_pdf_externally": True}
        }  # This setting makes PDFs download instead of opening in the viewer.
        (preferences_directory / "Preferences").write_text(
            json.dumps(preferences), encoding="utf-8"
        )  # Save the setting before the browser starts.
        logger.info(
            "Launching Chromium (headless=%s)", RUN_HEADLESS
        )  # Record that the browser is starting.
        self.context = self.playwright.chromium.launch_persistent_context(  # Start Chromium using the profile folder.
            self.profile_directory.name, headless=RUN_HEADLESS, accept_downloads=True
        )  # Choose window visibility and allow downloads.
        self.context.set_default_timeout(
            PAGE_TIMEOUT_MILLISECONDS
        )  # Apply the time limit to actions and navigation.

    def new_page(
        self,
    ) -> Page:  # Returns a new tab, restarting the browser if necessary.
        if self.context is not None:  # Is there a browser from earlier?
            try:  # It may have crashed or been closed since.
                return self.context.new_page()  # Normal case: open a tab in it.
            except PlaywrightError as error:  # The browser is no longer usable.
                logger.warning(
                    "Browser was lost (%s); relaunching", error
                )  # Explain why a new one is being started.
                self.close()  # Clean up the dead browser.
        self.launch()  # Start a replacement, or the very first browser.
        return self.context.new_page()  # Open a tab in it.

    def close(self) -> None:  # Closes the browser and deletes its temporary profile.
        if self.context is not None:  # Is there a browser to close?
            try:  # Closing a crashed browser can raise an error.
                self.context.close()  # Close it.
                logger.info("Chromium closed")  # Record the shutdown.
            except PlaywrightError:  # It had already gone.
                logger.debug(
                    "Chromium was already closed", exc_info=True
                )  # Note it for debugging; nothing else is needed.
            self.context = None  # Forget the old browser.
        if self.profile_directory is not None:  # Is there a profile folder?
            self.profile_directory.cleanup()  # Delete it to free disk space.
            self.profile_directory = None  # Forget it.


@contextmanager  # Lets the function below be used as "with transaction(...)".
def transaction(
    connection: sqlite3.Connection,
):  # Groups several writes so they all happen or none do.
    connection.execute("BEGIN IMMEDIATE")  # Reserve the database for writing.
    try:  # Watch for errors in the caller's block.
        yield  # The caller's statements run here.
    except BaseException:  # Any error, including Ctrl+C.
        connection.execute("ROLLBACK")  # Undo every change in this group.
        raise  # Pass the error on.
    connection.execute("COMMIT")  # No error, so make the changes permanent.


def create_tables(
    connection: sqlite3.Connection,
) -> None:  # Creates any missing tables and the index.
    for statement in TABLE_STATEMENTS:  # Go through the SQL statements.
        connection.execute(statement)  # Run each one.


def migrate_old_database(
    connection: sqlite3.Connection,
) -> None:  # Converts a database made by an earlier version, keeping all progress.
    columns = [
        column["name"] for column in connection.execute("PRAGMA table_info(documents)")
    ]  # Read the column names of the existing documents table.
    if "created_at" not in columns:  # Only the old layout has a created_at column.
        return  # New or already converted, so there is nothing to do.
    logger.info(
        "Converting the old database to the smaller layout"
    )  # Tell the user what is happening.
    table_names = [
        "product_groups",
        "document_types",
        "combination_runs",
        "documents",
        "document_categories_map",
    ]  # The tables to rebuild, parents before children.
    connection.execute(
        "PRAGMA foreign_keys = OFF"
    )  # Relationship checks must be off while tables are rebuilt.
    with transaction(
        connection
    ):  # If anything fails, the old database stays as it was.
        for table_name in table_names:  # Look at each old table.
            connection.execute(
                f"ALTER TABLE {table_name} RENAME TO old_{table_name}"
            )  # Rename it out of the way.
        create_tables(connection)  # Create the new, smaller tables.
        connection.execute(
            "INSERT INTO product_groups SELECT root_family_id, product_group_name FROM old_product_groups"
        )  # Copy the product groups.
        connection.execute(
            "INSERT INTO document_types SELECT doc_category_id, document_type_name FROM old_document_types"
        )  # Copy the document types.
        for old_run in connection.execute(
            "SELECT * FROM old_combination_runs"
        ).fetchall():  # Read each old search record.
            save_combination(
                connection,
                old_run["root_family_id"],
                old_run["doc_category_id"],  # Save it again for the same pair.
                CombinationStatus[old_run["status"].upper()],
                old_run["total_links_found"],
            )  # Convert the status word to its number and keep the link count.
        for old_document in connection.execute(
            "SELECT * FROM old_documents"
        ).fetchall():  # Read each old document record.
            checksum = old_document["sha256_checksum"]  # The old checksum is text.
            status = DownloadStatus[
                old_document["download_status"].upper()
            ]  # Convert the status word to its number.
            connection.execute(  # Insert the converted record.
                "INSERT INTO documents VALUES (NULL, ?, ?, ?, ?, ?, ?, ?, ?, ?)",  # NULL lets SQLite assign the numeric key.
                (
                    compact_url(old_document["extracted_url"]),
                    compact_url(
                        old_document["resolved_pdf_url"]
                    ),  # Shorten both addresses.
                    old_document["normalized_filename"],  # Keep the filename.
                    (
                        old_document["content_type"]
                        if status == DownloadStatus.SKIPPED_NON_PDF
                        else None
                    ),  # Keep the content type only where it matters.
                    old_document["file_size_bytes"],
                    bytes.fromhex(checksum) if checksum else None,
                    status,  # Keep the size and store the checksum as bytes.
                    (old_document["error_message"] or "")[:MAXIMUM_ERROR_LENGTH]
                    or None,  # Shorten any error message.
                    int(datetime.fromisoformat(old_document["updated_at"]).timestamp()),
                ),
            )  # Convert the text date to seconds.
        for old_mapping in connection.execute(
            "SELECT * FROM old_document_categories_map"
        ).fetchall():  # Read each old appearance record.
            connection.execute(  # Insert it in the new form.
                "INSERT OR IGNORE INTO document_categories_map "  # Skip anything already there.
                "SELECT document_id, ?, ? FROM documents WHERE extracted_url = ?",  # Look up the document's numeric key from its address.
                (
                    old_mapping["root_family_id"],
                    old_mapping["doc_category_id"],
                    compact_url(old_mapping["extracted_url"]),
                ),
            )  # The values for the three placeholders.
        for table_name in reversed(table_names):  # Remove children before parents.
            connection.execute(f"DROP TABLE old_{table_name}")  # Delete the old table.


def open_database() -> sqlite3.Connection:  # Opens the database file and prepares it.
    connection = sqlite3.connect(
        DATABASE_PATH, isolation_level=None
    )  # Open or create the file; transactions are started explicitly.
    connection.row_factory = sqlite3.Row  # Allows columns to be read by name.
    for pragma in (
        "journal_mode = DELETE",
        "synchronous = FULL",
        "temp_store = MEMORY",
    ):  # DELETE mode keeps everything in one file, and FULL protects it in a power cut.
        connection.execute(f"PRAGMA {pragma}")  # Apply each setting.
        logger.debug("Applied PRAGMA %s", pragma)  # Record it.
    migrate_old_database(connection)  # Upgrade an old layout first.
    connection.execute(
        "PRAGMA foreign_keys = ON"
    )  # Reject rows that point to missing records.
    create_tables(connection)  # Create anything that does not exist yet.
    connection.execute(
        f"PRAGMA user_version = {DATABASE_VERSION}"
    )  # Store the layout version in the file.
    return connection  # Give the ready connection to the caller.


def close_database(
    connection: sqlite3.Connection,
) -> None:  # Shrinks and closes the database.
    try:  # Shrinking is helpful but optional.
        connection.execute("VACUUM")  # VACUUM rewrites the file without unused space.
    except sqlite3.Error:  # For example, the disk is full.
        logger.warning(
            "Could not compact the database", exc_info=True
        )  # Report it; the data is still safe.
    connection.close()  # Close the file.


def compact_url(
    full_url: str | None,
) -> str | None:  # Shortens an address before it is stored or searched.
    return (
        full_url.removeprefix(STORED_URL_PREFIX) if full_url else None
    )  # Remove the common prefix; empty values stay empty.


def refresh_cutoff() -> (
    int
):  # Returns the oldest timestamp that still counts as recent.
    return (
        int(time.time()) - REFRESH_AFTER_DAYS * 24 * 60 * 60
    )  # Now, minus the refresh period in seconds.


def save_combination(
    connection, root_family_id, doc_category_id, status, total_links_found=0
) -> None:  # Records the progress of one search.
    connection.execute(  # Run one statement, which SQLite saves immediately.
        "INSERT INTO combination_runs VALUES (?, ?, ?, ?, ?) ON CONFLICT DO UPDATE SET status = excluded.status, "  # Add the row, or update it if the pair already exists.
        "total_links_found = excluded.total_links_found, last_updated_at = excluded.last_updated_at",  # Update the link count and time too.
        (root_family_id, doc_category_id, status, total_links_found, int(time.time())),
    )  # Values for the placeholders; placeholders prevent SQL injection.


def save_document(
    connection,
    document_url,
    status,
    resolved_pdf_url=None,
    normalized_filename=None,  # Adds or updates one document record.
    content_type=None,
    file_size_bytes=None,
    sha256_checksum=None,
    error_message=None,
) -> None:  # Details that are not given are stored as empty.
    connection.execute(  # Run one statement.
        "INSERT INTO documents VALUES (NULL, ?, ?, ?, ?, ?, ?, ?, ?, ?) ON CONFLICT(extracted_url) DO UPDATE SET "  # Add a row, or update the row with the same address.
        "resolved_pdf_url = excluded.resolved_pdf_url, normalized_filename = excluded.normalized_filename, "  # Update where the file is.
        "content_type = excluded.content_type, file_size_bytes = excluded.file_size_bytes, "  # Update what the file is.
        "sha256_checksum = excluded.sha256_checksum, download_status = excluded.download_status, "  # Update its checksum and state.
        "error_message = excluded.error_message, updated_at = excluded.updated_at",  # Update the error and the time.
        (
            compact_url(document_url),
            compact_url(resolved_pdf_url),
            normalized_filename,
            content_type,  # Addresses are shortened here.
            file_size_bytes,
            sha256_checksum,
            status,
            (error_message or "")[:MAXIMUM_ERROR_LENGTH]
            or None,  # The error message is cut to the length limit.
            int(time.time()),
        ),
    )  # Record the current time.
    logger.debug(
        "SQLite saved %s as %s", document_url, status.name
    )  # Note what was saved.


def find_document(
    connection, column_name: str, value
):  # Fetches one document record by a given column.
    return connection.execute(
        f"SELECT * FROM documents WHERE {column_name} = ?", (value,)
    ).fetchone()  # Column names come only from this script; the value uses a placeholder.


def is_valid_pdf_file(path: Path) -> bool:  # Checks that a path holds a PDF.
    if not path.is_file():  # The file does not exist.
        return False  # So it cannot be used.
    with path.open("rb") as pdf_file:  # Open it for reading bytes.
        return (
            pdf_file.read(5) == b"%PDF-"
        )  # Every PDF starts with these five characters.


def saved_file_matches(
    row,
) -> bool:  # Checks that the file on disk still matches its record.
    if (
        row is None or not row["normalized_filename"]
    ):  # Is there no record or no filename?
        return False  # Then there is nothing to match.
    path = DOWNLOAD_DIRECTORY / row["normalized_filename"]  # Where the file should be.
    return is_valid_pdf_file(path) and row["file_size_bytes"] in (
        None,
        path.stat().st_size,
    )  # It must be a PDF with the recorded size.


def build_normalized_filename(
    resolved_pdf_url: str,
) -> str:  # Builds a safe filename from the final address.
    original_name = unquote(
        urlsplit(resolved_pdf_url).path.rstrip("/").split("/")[-1]
    ).lower()  # Take the last part of the path, decoded and in lowercase.
    filename_stem = re.sub(
        r"[^a-z0-9]+", "_", original_name.removesuffix(".pdf")
    ).strip(
        "_"
    )  # Turn each run of other characters into one underscore and trim the ends.
    return f"{filename_stem[:150].rstrip('_') or 'document'}.pdf"  # Limit the length and fall back to "document" if nothing is left.


def choose_filename(
    connection, document_url: str, resolved_pdf_url: str
) -> str:  # Finds a name that no different file is using.
    base_filename = build_normalized_filename(resolved_pdf_url)  # The preferred name.
    candidate_filename, suffix_number = (
        base_filename,
        0,
    )  # Start with that name and no number.
    while True:  # Keep trying until a name works.
        owner = find_document(
            connection, "normalized_filename", candidate_filename
        )  # Find the record using this name, if any.
        if (
            owner is None
            or owner["extracted_url"]
            == compact_url(
                document_url
            )  # Use it if it is free or already belongs to this link...
            or owner["resolved_pdf_url"] == compact_url(resolved_pdf_url)
        ):  # ...or belongs to a link that leads to the same file.
            return candidate_filename  # This name is safe.
        suffix_number += 1  # Otherwise try the next number.
        candidate_filename = f"{base_filename.removesuffix('.pdf')}_{suffix_number}.pdf"  # Add the number before ".pdf".


def calculate_sha256(path: Path) -> bytes:  # Calculates a file's checksum.
    with path.open("rb") as pdf_file:  # Open it for reading bytes.
        return hashlib.file_digest(
            pdf_file, "sha256"
        ).digest()  # Read it in pieces and return the 32-byte result.


def wait_for_page_to_settle(page: Page) -> None:  # Waits for a page to finish loading.
    page.wait_for_load_state("load")  # Wait for the page's load event.
    try:  # Some pages never stop making requests.
        page.wait_for_load_state(
            "networkidle", timeout=10_000
        )  # Give the network up to ten seconds to go quiet.
    except PlaywrightTimeoutError:  # It stayed busy.
        logger.debug("Network still busy; continuing")  # Continue anyway.


def select_dropdown_value(
    page: Page, selector: str, value: str
) -> None:  # Chooses a dropdown value the way a user would.
    page.wait_for_function(  # Wait until the browser reports that the option can be chosen.
        """([selector, value]) => {  // This JavaScript receives the selector and value.
            const dropdown = document.querySelector(selector);  // Find the dropdown.
            return dropdown && !dropdown.disabled  // It must exist and be enabled.
                && [...dropdown.options].some(option => option.value === value && !option.disabled);  // It must also offer the wanted option.
        }  // End of the JavaScript check.
        """,  # End of the embedded text.
        arg=[selector, value],
        timeout=20_000,
    )  # Values passed to the check, and a time limit.
    dropdown = page.locator(selector)  # A handle to the dropdown.
    logger.info("Selecting %s in %s", value, selector)  # Record the choice.
    if dropdown.is_visible():  # Is the normal dropdown visible?
        dropdown.select_option(
            value=value
        )  # Yes: select the option, which triggers the page's update.
    else:  # No: the site has covered it with its own control.
        dropdown.evaluate(  # Change it with JavaScript instead.
            """(element, value) => {  // This JavaScript receives the dropdown and value.
                element.value = value;  // Set the value.
                element.dispatchEvent(new Event('change', { bubbles: true }));  // Announce the change so the page reacts.
            }  // End of the JavaScript.
        """,  # End of the embedded text.
            value,
        )  # The value to set.
    wait_for_page_to_settle(page)  # Wait for the page's updates to finish.


def read_options(
    page: Page, selector: str
) -> list[tuple[str, str]]:  # Reads the choices offered by a dropdown.
    page.wait_for_function(  # Wait until real choices have loaded.
        "selector => { const dropdown = document.querySelector(selector); "  # JavaScript that finds the dropdown.
        "return dropdown && !dropdown.disabled && dropdown.options.length > 1; }",  # True once it is enabled and holds more than the placeholder.
        arg=selector,
    )  # The selector passed to the JavaScript.
    options = page.locator(
        f"{selector} option"
    ).evaluate_all(  # Read all of its options.
        "items => items.filter(item => !item.disabled).map(item => [item.value, item.textContent.trim()])"
    )  # Keep enabled ones as number and name pairs.
    return [
        (value, name) for value, name in options if value.isdigit()
    ]  # The placeholder has no positive number, so it is dropped.


def collect_links(
    session: BrowserSession, root_family_id: str, doc_category_id: str
) -> list[str]:  # Runs one search and returns every literature link.
    page = session.new_page()  # Open a fresh tab.
    navigation_statuses = []  # Collects the status code of each page load.
    page.on(
        "response",
        lambda response: (
            navigation_statuses.append(
                response.status
            )  # Listen for server responses and record the status...
            if response.request.is_navigation_request()
            and response.frame == page.main_frame
            else None
        ),
    )  # ...only for loads of the main page.
    try:  # The tab is closed whatever happens.
        try:  # First try using the page as a person would.
            page.goto(
                START_PAGE_URL, wait_until="domcontentloaded"
            )  # Open the search form.
            wait_for_page_to_settle(page)  # Wait for it to load.
            select_dropdown_value(
                page, "#productsList", root_family_id
            )  # Choose the product group.
            select_dropdown_value(
                page, "#docCategoryIdList", doc_category_id
            )  # Choose the document type.
            search_form = page.locator("form").filter(
                has=page.locator("#productsList")
            )  # Find the form that holds these dropdowns, not the site header search.
            search_form.locator(
                'input[type="submit"], input[value="Search"], button:has-text("Search"), '  # Look for the Search button in its possible forms...
                'a:has-text("Search")'
            ).first.click(
                timeout=15_000
            )  # ...and click the first match.
            page.wait_for_url("**/techdoc/results**")  # Wait for the results address.
            wait_for_page_to_settle(page)  # Let the results load.
            view_all_link = page.locator(
                'a[href*="viewAllResults"]'
            ).first  # The link that expands the list.
            view_all_link.wait_for(
                state="attached", timeout=10_000
            )  # It can appear late, so wait for it.
            view_all_link.click()  # Click it.
            page.wait_for_url(
                re.compile("litCount=all")
            )  # The address changes once all results are requested.
        except (
            PlaywrightError
        ) as error:  # A button or link was missing, or something timed out.
            logger.info(
                "Opening the full results address directly (%s)",
                str(error).splitlines()[0],
            )  # Say that the direct address is being used.
            page.goto(
                RESULTS_URL_TEMPLATE.format(
                    root_family_id, doc_category_id
                ),  # Load the complete list directly, so a partial list is never accepted.
                wait_until="domcontentloaded",
            )  # Wait for the document to arrive.
        wait_for_page_to_settle(page)  # Let it finish loading.
        if (
            navigation_statuses and navigation_statuses[-1] >= 400
        ):  # Did the server return an error?
            raise PlaywrightError(
                f"Results page returned HTTP {navigation_statuses[-1]}"
            )  # Fail, so this is not mistaken for an empty result.
        if (
            "/results" not in page.url or "access denied" in page.title().lower()
        ):  # Were we redirected or blocked?
            raise PlaywrightError(
                f"Unexpected results page: {page.url}"
            )  # Fail for the same reason.
        links = page.locator(DOCUMENT_LINK_SELECTOR)  # All matching links.
        try:  # There may be none.
            links.first.wait_for(
                state="attached", timeout=FIRST_RESULT_TIMEOUT_MILLISECONDS
            )  # Wait for the first one.
        except PlaywrightTimeoutError:  # None appeared.
            return []  # Report an empty result.
        deadline = (
            time.monotonic() + RESULTS_TIMEOUT_SECONDS
        )  # Latest time to keep waiting.
        previous_count, unchanged_checks = (
            -1,
            0,
        )  # No previous count, and no unchanged checks yet.
        while unchanged_checks < 3:  # Stop once the count has held steady three times.
            if time.monotonic() > deadline:  # Has it taken too long?
                raise PlaywrightError(
                    "Results list never stopped changing"
                )  # Fail rather than save a partial list.
            current_count = links.count()  # Count the links now.
            unchanged_checks = (
                unchanged_checks + 1 if current_count == previous_count else 0
            )  # Count another steady check, or start over.
            previous_count = current_count  # Remember the count for next time.
            page.wait_for_timeout(1_500)  # Pause before checking again.
        link_targets = links.evaluate_all(
            "items => items.map(item => item.getAttribute('href'))"
        )  # Read the raw address of every link.
        document_urls = {}  # A dictionary removes repeats and keeps page order.
        for link_target in link_targets:  # Examine each address.
            address_parts = urlsplit(
                urljoin(page.url, link_target.strip())
            )  # Turn it into a full address and split it into parts.
            host_name = address_parts.hostname or ""  # The website name.
            is_allowed_host = host_name == ALLOWED_DOMAIN or host_name.endswith(
                "." + ALLOWED_DOMAIN
            )  # Is it ti.com or one of its subdomains?
            if is_allowed_host and address_parts.path.startswith(
                "/lit/"
            ):  # Keep only TI literature links.
                document_url = urlunsplit(
                    (
                        DOCUMENT_URL_SCHEME,
                        address_parts.netloc,
                        address_parts.path,  # Rebuild the address using HTTPS...
                        address_parts.query,
                        "",
                    )
                )  # ...keeping the query and dropping the page anchor.
                document_urls[document_url] = None  # Remember it once.
                logger.debug("Extracted URL: %s", document_url)  # Record it.
        return list(document_urls)  # Return the addresses.
    finally:  # Runs after success or failure.
        close_page(page)  # Close the tab.


def close_page(page: Page) -> None:  # Closes a tab without raising errors.
    try:  # The browser may already be gone.
        page.close()  # Close it.
    except PlaywrightError:  # It could not be closed.
        logger.debug("Tab was already closed")  # That is harmless.


def start_pdf_download(
    page: Page, document_url: str
) -> Download:  # Opens a link and waits for the PDF download to start.
    with page.expect_download(
        timeout=DOWNLOAD_TIMEOUT_MILLISECONDS
    ) as pending_download:  # Start listening before navigating, so the download is not missed.
        logger.info("Navigating to %s", document_url)  # Record the visit.
        try:  # Navigation raises an error when it turns into a download.
            response = page.goto(
                document_url, wait_until="commit"
            )  # Open the link, following redirects.
            if response is not None and response.status in (
                404,
                410,
            ):  # Has the document been removed?
                raise PermanentDocumentError(
                    f"HTTP {response.status}"
                )  # Report it as permanent.
            if (
                response is not None and response.status >= 400
            ):  # Any other server error?
                raise PlaywrightError(
                    f"HTTP {response.status} for {document_url}"
                )  # Report it as temporary.
        except PlaywrightError as error:  # Look at the navigation error.
            if "Download is starting" not in str(
                error
            ) and "interrupted by another" not in str(
                error
            ):  # Is it something other than "a download began"?
                raise  # Then it is a real error.
    return pending_download.value  # Return the download that started.


def discard_download(
    download: Download,
) -> None:  # Deletes Playwright's temporary copy of a download.
    try:  # Cleanup must never fail a document.
        download.cancel()  # Stop it if it is still transferring.
        download.delete()  # Delete the temporary file so they do not pile up.
    except PlaywrightError:  # There was nothing to remove.
        logger.debug("Temporary download already removed")  # That is harmless.


def fetch_document(
    connection, page: Page, document_url: str
) -> DownloadStatus:  # Follows one link and saves its PDF.
    download = start_pdf_download(page, document_url)  # Follow the redirects.
    try:  # The temporary file is removed however this ends.
        address_parts = urlsplit(download.url)  # Split the final address.
        resolved_pdf_url = urlunsplit(
            (address_parts.scheme, address_parts.netloc, address_parts.path, "", "")
        )  # Drop the query, such as the "?ts=" timestamp.
        logger.info(
            "Resolved PDF URL: %s", resolved_pdf_url
        )  # Record the final address.
        aliases = connection.execute(  # Look for other links that already saved this file.
            "SELECT * FROM documents WHERE resolved_pdf_url = ? AND extracted_url != ? AND download_status = ?",  # Match the same final address, a different link and a saved status.
            (
                compact_url(resolved_pdf_url),
                compact_url(document_url),
                DownloadStatus.DOWNLOADED,
            ),
        ).fetchall()  # Values for the placeholders.
        if any(
            saved_file_matches(alias) for alias in aliases
        ):  # Is one of those files still intact?
            save_document(
                connection,
                document_url,
                DownloadStatus.SKIPPED_DUPLICATE,
                resolved_pdf_url,
            )  # Record this link as a duplicate.
            return DownloadStatus.SKIPPED_DUPLICATE  # No second copy is needed.

        normalized_filename = choose_filename(
            connection, document_url, resolved_pdf_url
        )  # Choose a local filename.
        destination = DOWNLOAD_DIRECTORY / normalized_filename  # The full path for it.
        if is_valid_pdf_file(destination):  # Is a valid copy already there?
            logger.debug("Already on disk: %s", destination)  # Then reuse it.
        else:  # Otherwise save it.
            partial_path = destination.with_suffix(
                ".part"
            )  # Write to a temporary name so a partial file is never mistaken as complete.
            try:  # Remove the temporary file on any failure.
                download.save_as(partial_path)  # Save the download.
                with partial_path.open("rb") as partial_file:  # Open the saved file.
                    header = partial_file.read(1024)  # Read its first bytes.
                if not header.startswith(b"%PDF-"):  # Is it something other than a PDF?
                    if header.lstrip().startswith(
                        b"<"
                    ):  # Does it look like a web page?
                        raise PlaywrightError(
                            "Received a web page instead of a PDF"
                        )  # It is probably an error page, so try again later.
                    content_type = mimetypes.guess_type(download.suggested_filename)[
                        0
                    ]  # Otherwise guess what kind of file it is.
                    save_document(
                        connection,
                        document_url,
                        DownloadStatus.SKIPPED_NON_PDF,  # Record it as not a PDF...
                        resolved_pdf_url,
                        content_type=content_type,
                    )  # ...with its address and type.
                    return (
                        DownloadStatus.SKIPPED_NON_PDF
                    )  # It will be skipped from now on.
                partial_path.replace(
                    destination
                )  # It is a good PDF, so give it its final name.
                logger.info("Downloaded: %s", destination)  # Report the new file.
            finally:  # Whether or not it worked.
                partial_path.unlink(
                    missing_ok=True
                )  # Delete any leftover temporary file.

        file_size_bytes, checksum = destination.stat().st_size, calculate_sha256(
            destination
        )  # Measure the file and calculate its checksum.
        with transaction(connection):  # Make the next two changes together.
            connection.execute(  # If an older record held this filename...
                "UPDATE documents SET normalized_filename = NULL, download_status = ? "  # ...clear its name and mark it a duplicate...
                "WHERE normalized_filename = ? AND extracted_url != ?",  # ...but leave this link's own record alone.
                (
                    DownloadStatus.SKIPPED_DUPLICATE,
                    normalized_filename,
                    compact_url(document_url),
                ),
            )  # Values for the placeholders.
            save_document(
                connection,
                document_url,
                DownloadStatus.DOWNLOADED,
                resolved_pdf_url,  # Record the successful download.
                normalized_filename,
                file_size_bytes=file_size_bytes,
                sha256_checksum=checksum,
            )  # Include the file's details.
        return DownloadStatus.DOWNLOADED  # Report success.
    finally:  # Runs after success, skipping or an error.
        discard_download(download)  # Free the temporary disk space.


def is_already_handled(
    connection, row
) -> bool:  # Decides from the record and the disk whether work is needed.
    if row is None:  # The link has never been seen.
        return False  # It needs processing.
    if row["download_status"] in (
        DownloadStatus.SKIPPED_NON_PDF,
        DownloadStatus.UNAVAILABLE,
    ):  # Is it a known non-PDF or removed document?
        return True  # Nothing to download.
    if row["download_status"] == DownloadStatus.DOWNLOADED:  # Was it saved before?
        return saved_file_matches(row)  # Skip only if the file is still intact.
    if (
        row["download_status"] == DownloadStatus.SKIPPED_DUPLICATE
    ):  # Is it a duplicate of another link?
        owners = connection.execute(
            "SELECT * FROM documents WHERE resolved_pdf_url = ? AND download_status = ?",  # Find the link that saved the file.
            (row["resolved_pdf_url"], DownloadStatus.DOWNLOADED),
        ).fetchall()  # Match on the final address and a saved status.
        return any(
            saved_file_matches(owner) for owner in owners
        )  # Skip only if that file is still intact.
    return False  # New or failed links need work.


def process_document(
    session, connection, document_url: str, run_state: dict
) -> DownloadStatus:  # Handles one link, with retries, and returns the outcome.
    row = find_document(
        connection, "extracted_url", compact_url(document_url)
    )  # Look up what is already known.
    is_fresh = (
        row is not None and row["updated_at"] > refresh_cutoff()
    )  # Was the record updated within the refresh period?
    if is_fresh and is_already_handled(
        connection, row
    ):  # A recent, complete record needs no network request.
        logger.debug("SQLite hit, skipping: %s", document_url)  # Record the skip.
        return DownloadStatus(row["download_status"])  # Return the saved status.
    link_path = urlsplit(
        document_url
    ).path.lower()  # Look at the path part of the address.
    if not (
        link_path.startswith(("/lit/pdf/", "/lit/gpn/")) or link_path.endswith(".pdf")
    ):  # Is it clearly not a PDF link, such as a ZIP or web page?
        save_document(
            connection,
            document_url,
            DownloadStatus.SKIPPED_NON_PDF,  # Record that...
            content_type=mimetypes.guess_type(link_path)[0],
        )  # ...with the likely file type.
        return DownloadStatus.SKIPPED_NON_PDF  # Do not visit it.
    status, error_message = (
        DownloadStatus.FAILED,
        "",
    )  # Assume failure until an attempt succeeds.
    for attempt_number in range(
        1, MAXIMUM_ATTEMPTS + 1
    ):  # Try a limited number of times.
        page = None  # No tab yet.
        try:  # Run one attempt.
            page = session.new_page()  # Open a tab, restarting the browser if needed.
            return fetch_document(
                connection, page, document_url
            )  # Download the document.
        except PermanentDocumentError as error:  # It no longer exists.
            status, error_message = DownloadStatus.UNAVAILABLE, str(
                error
            )  # Remember that, so it is not counted as a failure.
            break  # Retrying would not help.
        except (
            PlaywrightError,
            OSError,
            sqlite3.Error,
        ) as error:  # A browser, disk or database problem that may pass.
            error_message = str(error)  # Keep the message.
            logger.warning(
                "Attempt %d/%d failed for %s: %s",
                attempt_number,
                MAXIMUM_ATTEMPTS,  # Report which attempt failed...
                document_url,
                error_message,
            )  # ...and why.
            logger.debug("Traceback", exc_info=True)  # Full details for debugging.
            if attempt_number < MAXIMUM_ATTEMPTS:  # Is another attempt left?
                time.sleep(5 * attempt_number)  # Wait a little longer each time.
        finally:  # Runs after every attempt.
            if page is not None:  # Was a tab opened?
                close_page(page)  # Close it.
    if row is not None and saved_file_matches(
        row
    ):  # If a good file already exists, a failed recheck must not erase it.
        return DownloadStatus.DOWNLOADED  # Keep the existing record.
    save_document(
        connection, document_url, status, error_message=error_message
    )  # Save the failure.
    logger.error("Giving up on %s: %s", document_url, error_message)  # Report it.
    return status  # Return the outcome.


def discover_options(
    session, root_family_id: str | None
) -> list[tuple[str, str]]:  # Reads product groups, or one group's document types.
    for attempt_number in range(
        1, MAXIMUM_ATTEMPTS + 1
    ):  # Try a limited number of times.
        page = None  # No tab yet.
        try:  # Run one attempt.
            page = session.new_page()  # Open a tab.
            page.goto(
                START_PAGE_URL, wait_until="domcontentloaded"
            )  # Open the search form.
            wait_for_page_to_settle(page)  # Wait for it.
            if root_family_id is None:  # No group given means the groups are wanted.
                return read_options(page, "#productsList")  # Return them.
            select_dropdown_value(
                page, "#productsList", root_family_id
            )  # Otherwise choose the group first.
            return read_options(
                page, "#docCategoryIdList"
            )  # Return the document types it offers.
        except PlaywrightError:  # The page did not behave.
            logger.warning(
                "Discovery attempt %d failed", attempt_number, exc_info=True
            )  # Report it.
            time.sleep(5 * attempt_number)  # Pause before trying again.
        finally:  # Runs after every attempt.
            if page is not None:  # Was a tab opened?
                close_page(page)  # Close it.
    return []  # Every attempt failed.


def process_combination(
    session, connection, root_family_id, doc_category_id, run_state: dict
) -> None:  # Searches one group and type, then handles its documents.
    save_combination(
        connection, root_family_id, doc_category_id, CombinationStatus.IN_PROGRESS
    )  # Mark it as started, so an interruption is noticed.
    document_urls = None  # No links yet.
    for attempt_number in range(
        1, MAXIMUM_ATTEMPTS + 1
    ):  # Try the search a limited number of times.
        try:  # Run one search.
            document_urls = collect_links(
                session, root_family_id, doc_category_id
            )  # Collect the links.
            break  # It worked, so stop retrying.
        except PlaywrightError:  # The search failed.
            logger.warning(
                "Search attempt %d failed", attempt_number, exc_info=True
            )  # Report it.
            time.sleep(5 * attempt_number)  # Pause before trying again.
    if document_urls is None:  # Did every attempt fail?
        save_combination(
            connection, root_family_id, doc_category_id, CombinationStatus.FAILED
        )  # Mark it for the next run.
        run_state["failures"] += 1  # Count the failure.
        return  # Move to the next search.

    with transaction(connection):  # Save the whole list in one fast transaction.
        for document_url in document_urls:  # Register every link first.
            connection.execute(
                "INSERT OR IGNORE INTO documents (extracted_url, download_status, updated_at) "  # Add it only if it is new...
                "VALUES (?, ?, ?)",  # ...with placeholders for its values.
                (
                    compact_url(document_url),
                    DownloadStatus.DISCOVERED,
                    int(time.time()),
                ),
            )  # It starts as discovered.
            connection.execute(
                "INSERT OR IGNORE INTO document_categories_map "  # Also record that it appeared in this search.
                "SELECT document_id, ?, ? FROM documents WHERE extracted_url = ?",  # Look up its numeric key.
                (root_family_id, doc_category_id, compact_url(document_url)),
            )  # Values for the placeholders.
    logger.info("Found %d links", len(document_urls))  # Report the number of links.

    has_temporary_failure = False  # Tracks whether any document needs another try.
    for document_number, document_url in enumerate(
        document_urls, start=1
    ):  # Handle the documents one at a time.
        logger.info(
            "Document %d of %d", document_number, len(document_urls)
        )  # Show progress.
        if (
            process_document(session, connection, document_url, run_state)
            == DownloadStatus.FAILED
        ):  # Process it and see whether it failed.
            has_temporary_failure = True  # This search is not finished.
            run_state["failures"] += 1  # Count it towards the total.
            run_state[
                "consecutive_failures"
            ] += 1  # Count it towards the current streak.
            if (
                run_state["consecutive_failures"] >= MAXIMUM_CONSECUTIVE_FAILURES
            ):  # Have too many failed in a row?
                save_combination(
                    connection,
                    root_family_id,
                    doc_category_id,
                    CombinationStatus.FAILED,  # Mark the search for another run...
                    len(document_urls),
                )  # ...with its link count.
                raise TooManyFailures(
                    f"{MAXIMUM_CONSECUTIVE_FAILURES} documents failed in a row"
                )  # Stop the whole run.
        else:  # The document was handled.
            run_state["consecutive_failures"] = 0  # So the streak ends.
    if has_temporary_failure:  # Did anything fail temporarily?
        status = CombinationStatus.FAILED  # Run this search again next time.
    else:  # Otherwise it is finished.
        status = (
            CombinationStatus.COMPLETED if document_urls else CombinationStatus.EMPTY
        )  # Choose completed or empty.
    save_combination(
        connection, root_family_id, doc_category_id, status, len(document_urls)
    )  # Save the result.


def run_catalog(
    session, connection, run_state: dict
) -> None:  # Visits every product group and document type.
    product_groups = discover_options(
        session, None
    )  # Read the product groups from the website.
    if not product_groups:  # Was none found?
        raise TooManyFailures(
            "Could not read the product group list"
        )  # There is nothing to do, so stop.
    for group_number, (root_family_id, group_name) in enumerate(
        product_groups, start=1
    ):  # Outer loop: one product group at a time.
        logger.info(
            "Product group %d/%d: %s", group_number, len(product_groups), group_name
        )  # Show progress.
        connection.execute(
            "INSERT INTO product_groups VALUES (?, ?) ON CONFLICT DO UPDATE SET "  # Save the group...
            "product_group_name = excluded.product_group_name",
            (root_family_id, group_name),
        )  # ...or update its name.
        document_types = discover_options(
            session, root_family_id
        )  # Read the document types for this group.
        if not document_types:  # Could they not be read?
            run_state["failures"] += 1  # Count that as a failure.
        for type_number, (doc_category_id, type_name) in enumerate(
            document_types, start=1
        ):  # Inner loop: one document type at a time.
            logger.info(
                "Document type %d/%d: %s", type_number, len(document_types), type_name
            )  # Show progress.
            connection.execute(
                "INSERT INTO document_types VALUES (?, ?) ON CONFLICT DO UPDATE SET "  # Save the type...
                "document_type_name = excluded.document_type_name",
                (doc_category_id, type_name),
            )  # ...or update its name.
            previous_run = connection.execute(  # Look up earlier progress.
                "SELECT status, last_updated_at FROM combination_runs WHERE root_family_id = ? AND doc_category_id = ?",  # Read its state and age.
                (root_family_id, doc_category_id),
            ).fetchone()  # For this pair only.
            finished = (
                CombinationStatus.COMPLETED,
                CombinationStatus.EMPTY,
            )  # The states that mean no work is left.
            if (
                previous_run
                and previous_run["status"] in finished
                and previous_run["last_updated_at"] > refresh_cutoff()
            ):  # Was it finished recently?
                logger.debug(
                    "SQLite hit, combination %s/%s", root_family_id, doc_category_id
                )  # Record the skip.
                continue  # Go to the next type.
            try:  # One bad search must not stop the others.
                process_combination(
                    session, connection, root_family_id, doc_category_id, run_state
                )  # Do the search and downloads.
            except (PlaywrightError, OSError, sqlite3.Error):  # An unexpected problem.
                logger.exception(
                    "Combination failed: %s/%s", root_family_id, doc_category_id
                )  # Report it in full.
                save_combination(
                    connection,
                    root_family_id,
                    doc_category_id,
                    CombinationStatus.FAILED,
                )  # Mark it for the next run.
                run_state["failures"] += 1  # Count the failure.


def main() -> None:  # The starting point of the program.
    logging.basicConfig(
        level=logging.DEBUG,
        stream=sys.stdout,  # Show all messages, including debug ones, on the console.
        format="%(asctime)s - %(levelname)s - %(funcName)s - %(message)s",
    )  # Each line shows time, level, function and message.
    logger.info("Scraper starting")  # Announce the start.
    DOWNLOAD_DIRECTORY.mkdir(
        parents=True, exist_ok=True
    )  # Create the PDFs folder if needed.
    for leftover_path in DOWNLOAD_DIRECTORY.glob(
        "*.part"
    ):  # A crash can leave partial files behind.
        leftover_path.unlink()  # Delete them.
    run_state = {
        "failures": 0,
        "consecutive_failures": 0,
    }  # Counters shared across the run.
    connection, exit_code = None, 1  # No database yet, and assume failure.
    try:  # Ensures cleanup happens.
        connection = open_database()  # Open the database.
        with sync_playwright() as playwright:  # Start Playwright.
            session = BrowserSession(playwright)  # Create the browser manager.
            try:  # Make sure the browser is closed.
                run_catalog(session, connection, run_state)  # Do all the work.
                exit_code = (
                    1 if run_state["failures"] else 0
                )  # Exit code 1 if anything failed.
            finally:  # Runs however the work ends.
                session.close()  # Close the browser.
    except KeyboardInterrupt:  # The user pressed Ctrl+C.
        logger.warning(
            "Interrupted; run again to resume"
        )  # Progress is saved, so a new run resumes.
        exit_code = 130  # Standard exit code for Ctrl+C.
    except TooManyFailures as error:  # Too many failures.
        logger.error(
            "Stopping: %s. Run again later to resume.", error
        )  # Explain why the run stopped.
    except Exception:  # Any other error.
        logger.exception("Unexpected error")  # Show the full details.
    finally:  # Final cleanup.
        if connection is not None:  # Was the database opened?
            close_database(connection)  # Shrink and close it.
        logger.info(
            "Finished with %d failures, exit code %d", run_state["failures"], exit_code
        )  # Report the result.
    sys.exit(exit_code)  # End with that exit code.


if __name__ == "__main__":  # True when this file is run directly.
    main()  # Start the program.
