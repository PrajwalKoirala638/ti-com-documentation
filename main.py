"""Download PDFs for every TI.com product group and document type.

Run:
    python main.py

Run it again to resume. A saved PDF is never requested again. Search results older
than REFRESH_AFTER_DAYS are read again to find newly listed documents.
"""

import hashlib  # SHA-256 checksums.
import json  # Writes the Chromium preference file.
import logging  # Console logging.
import mimetypes  # Guesses file types from names.
import os  # Restarts the program in place.
import re  # Pattern matching.
import shutil  # Checks free disk space.
import signal  # Handles the "terminate" request from the operating system.
import socket  # Tests whether the network is back.
import sqlite3  # Progress database.
import sys  # Console stream and exit code.
import tempfile  # Temporary browser profiles.
import threading  # Runs the watchdog beside the scraper.
import time  # Timestamps and pauses.
from contextlib import contextmanager  # Builds the transaction helper.
from enum import IntEnum  # Named status numbers.
from pathlib import Path  # File paths.
from urllib.parse import unquote, urljoin, urlsplit, urlunsplit  # Web address handling.

from playwright.sync_api import Download, Page, sync_playwright  # Browser automation.
from playwright.sync_api import Error as PlaywrightError  # Playwright's general error.
from playwright.sync_api import (
    TimeoutError as PlaywrightTimeoutError,
)  # Playwright's timeout error.

SCRIPT_DIRECTORY = Path(__file__).resolve().parent  # Files stay beside the script.
START_PAGE_URL = "https://www.ti.com/technical-documents/techdoc"  # Search form.
RESULTS_URL_TEMPLATE = (
    START_PAGE_URL
    + "/results?viewType=mostuseful&rootFamilyId={0}&familyId={2}&docCategoryId={1}&litCount=all"
)  # Complete results in one load.
STORED_URL_PREFIX = "https://www.ti.com"  # Removed from stored addresses to save space.
ALLOWED_DOMAIN = "ti.com"  # Links elsewhere are ignored.
LOGIN_HOST = "login.ti.com"  # Reaching this host means the file is restricted.
DOCUMENT_URL_SCHEME = "https"  # Scheme for extracted links.
DOCUMENT_LINK_SELECTOR = 'a[href*="/lit/"]'  # Literature links.
GROUP_SELECTOR = "#productsList"  # Product group dropdown.
TYPE_SELECTOR = "#docCategoryIdList"  # Document type dropdown.
FAMILY_SELECTOR = '#familyIdList, select[name="familyId"], #familyId'  # Sub-family dropdown; the real one is not certain, so several are tried.
DATABASE_PATH = (
    SCRIPT_DIRECTORY / "ti_techdoc_catalog.sqlite3"
)  # The single database file.
DOWNLOAD_DIRECTORY = SCRIPT_DIRECTORY / "PDFs"  # Saved PDFs.
RUN_HEADLESS = False  # A visible browser is blocked less often.
MAXIMUM_TIMEOUT_SECONDS = 180  # No single wait is longer than three minutes.
PAGE_TIMEOUT_MILLISECONDS = (
    MAXIMUM_TIMEOUT_SECONDS * 1000
)  # Navigation and element limit.
OPTIONAL_DROPDOWN_TIMEOUT_MILLISECONDS = (
    20_000  # A dropdown that may not exist is not waited for long.
)
LIKELY_RESULT_CAP = 1000  # TI cuts result lists at about this many links.
DOWNLOAD_START_TIMEOUT_SECONDS = 90  # Limit for a link to produce a download.
FIRST_RESULT_TIMEOUT_MILLISECONDS = 30_000  # No link by then means no results.
REFRESH_AFTER_DAYS = 28  # Age at which search results are read again.
EMPTY_REFRESH_AFTER_DAYS = (
    1  # Empty results are doubted sooner, in case the page was broken.
)
MAXIMUM_ATTEMPTS = 3  # Same tab, then a new tab, then a new browser.
MAXIMUM_CONSECUTIVE_FAILURES = 15  # Stop if everything is failing.
DOCUMENTS_PER_BROWSER = 200  # Restart regularly to release memory.
PAUSE_BETWEEN_DOCUMENTS_SECONDS = 1  # Avoid hammering the website.
MINIMUM_FREE_BYTES = 500_000_000  # Stop before the disk fills.
MAXIMUM_NETWORK_WAITS = 12  # How long an outage is tolerated.
MAXIMUM_ERROR_LENGTH = 200  # Keeps stored messages short.
STALL_LIMIT_SECONDS = 600  # Silence this long means the program is frozen.
MAXIMUM_PROCESS_RESTARTS = 5  # Prevents an endless restart loop.
RESTART_COUNT_VARIABLE = (
    "TI_SCRAPER_RESTART_COUNT"  # Carries the count across restarts.
)


class DownloadStatus(IntEnum):  # State of one document link.
    DISCOVERED = 0  # Found but not processed.
    DOWNLOADED = 1  # Saved on disk.
    SKIPPED_NON_PDF = 2  # Not a PDF.
    SKIPPED_DUPLICATE = 3  # Another link saved the same file.
    FAILED = 4  # Temporary problem.
    SKIPPED_UNAVAILABLE = 5  # Needs a login, or was removed.


class CombinationStatus(IntEnum):  # State of one product group and document type.
    IN_PROGRESS = 1  # Links recorded, downloads unfinished.
    COMPLETED = 2  # Finished.
    EMPTY = 3  # No results.
    FAILED = 4  # Something must be retried.


TABLE_STATEMENTS = [  # Database layout, created only when missing.
    "CREATE TABLE IF NOT EXISTS product_groups (root_family_id INTEGER PRIMARY KEY, product_group_name TEXT NOT NULL)",  # Group names.
    "CREATE TABLE IF NOT EXISTS document_types (doc_category_id INTEGER PRIMARY KEY, document_type_name TEXT NOT NULL)",  # Type names.
    """CREATE TABLE IF NOT EXISTS catalog_options (  -- Cached dropdown lists.
        parent_id INTEGER NOT NULL,  -- 0 for product groups, otherwise the group.
        option_id INTEGER NOT NULL,  -- Number used by TI.
        option_name TEXT NOT NULL,  -- Visible text.
        position INTEGER NOT NULL,  -- Dropdown order.
        discovered_at INTEGER NOT NULL,  -- When it was read.
        PRIMARY KEY (parent_id, option_id)) WITHOUT ROWID""",  # One row per choice.
    """CREATE TABLE IF NOT EXISTS combination_runs (  -- Progress per search.
        root_family_id INTEGER NOT NULL REFERENCES product_groups,  -- Group.
        doc_category_id INTEGER NOT NULL REFERENCES document_types,  -- Type.
        status INTEGER NOT NULL CHECK (status BETWEEN 1 AND 4),  -- CombinationStatus.
        total_links_found INTEGER NOT NULL DEFAULT 0,  -- Link count.
        last_updated_at INTEGER NOT NULL,  -- When the search was read.
        PRIMARY KEY (root_family_id, doc_category_id)) WITHOUT ROWID""",  # One row per pair.
    """CREATE TABLE IF NOT EXISTS documents (  -- One row per link.
        document_id INTEGER PRIMARY KEY,  -- Short key.
        extracted_url TEXT NOT NULL UNIQUE,  -- Link on the results page.
        resolved_pdf_url TEXT,  -- Final address without query.
        normalized_filename TEXT UNIQUE,  -- Name in PDFs/.
        content_type TEXT,  -- Type of a non-PDF.
        file_size_bytes INTEGER,  -- Size when saved.
        sha256_checksum BLOB,  -- Checksum.
        download_status INTEGER NOT NULL CHECK (download_status BETWEEN 0 AND 5),  -- DownloadStatus.
        error_message TEXT,  -- Why it was skipped or failed.
        updated_at INTEGER NOT NULL)""",  # Last change.
    """CREATE TABLE IF NOT EXISTS document_categories_map (  -- Where links appeared.
        document_id INTEGER NOT NULL REFERENCES documents ON DELETE CASCADE,  -- Document.
        root_family_id INTEGER NOT NULL REFERENCES product_groups,  -- Group.
        doc_category_id INTEGER NOT NULL REFERENCES document_types,  -- Type.
        PRIMARY KEY (document_id, root_family_id, doc_category_id)) WITHOUT ROWID""",  # No repeats.
    "CREATE INDEX IF NOT EXISTS documents_by_resolved_url ON documents(resolved_pdf_url) WHERE resolved_pdf_url IS NOT NULL",  # Duplicate lookup.
]  # End of the layout.

logger = logging.getLogger("ti_catalog_scraper")  # Application logger.


class StopScraping(Exception):  # Ends the run when continuing is pointless or harmful.
    """The run cannot usefully continue."""


class SkipDocument(Exception):  # A link that must be skipped, not retried.
    """Login required or document removed."""


class RedactingFormatter(logging.Formatter):  # Keeps secrets out of the console.
    def format(self, record: logging.LogRecord) -> str:  # Called for every log line.
        text = super().format(record)  # Normal formatting, including tracebacks.
        text = re.sub(
            r"(login\.ti\.com[^\s'\"?#]*)[?#][^\s'\"]*", r"\1?[redacted]", text
        )  # Hide login queries.
        return re.sub(
            r"(?i)([?&#](?:access_token|id_token|token|code|state|session\w*|ticket|saml\w*|auth\w*|sig\w*)=)[^&\s'\"]+",  # Secret parameters...
            r"\1[redacted]",
            text,
        )  # ...are replaced.


class ActivityHandler(
    logging.StreamHandler
):  # Console output that remembers when it last wrote.
    def __init__(self) -> None:  # Writes to standard output.
        super().__init__(sys.stdout)  # Console only.
        self.last_activity = time.monotonic()  # Time of the latest message.

    def emit(self, record: logging.LogRecord) -> None:  # Called for every message.
        self.last_activity = time.monotonic()  # Progress is being made.
        super().emit(record)  # Print it.


def restart_process(
    reason: str,
) -> None:  # Last resort when Playwright itself is dead or frozen.
    restart_count = (
        int(os.environ.get(RESTART_COUNT_VARIABLE, "0")) + 1
    )  # Count this restart.
    logger.error(
        "Restarting the whole program (%d/%d): %s",
        restart_count,
        MAXIMUM_PROCESS_RESTARTS,
        reason,
    )  # Report.
    if restart_count > MAXIMUM_PROCESS_RESTARTS:  # It is not helping.
        logger.error("Too many restarts; run the script again later")  # Explain.
        os._exit(1)  # Exit even if a call is frozen.
    os.environ[RESTART_COUNT_VARIABLE] = str(restart_count)  # Pass it on.
    os.execv(
        sys.executable, [sys.executable, *sys.argv]
    )  # Start again; SQLite holds the progress.


def watch_for_stall(handler: ActivityHandler) -> None:  # Runs in its own thread.
    while True:  # For the life of the program.
        time.sleep(min(5, STALL_LIMIT_SECONDS))  # Check periodically.
        if (
            time.monotonic() - handler.last_activity > STALL_LIMIT_SECONDS
        ):  # Nothing has happened for too long.
            restart_process("no progress; a browser call is frozen")  # Recover.


# ----------------------------------------------------------------------------
# Browser
# ----------------------------------------------------------------------------
class BrowserSession:  # Owns Playwright, Chromium and the one working tab.
    def __init__(self) -> None:  # Nothing starts until a page is needed.
        self.playwright = None  # Driver.
        self.context = None  # Browser.
        self.page = None  # The only tab used.
        self.profile_directory = None  # Temporary profile.
        self.is_alive = False  # Set false when the browser disappears.
        self.documents_fetched = 0  # Counts towards the periodic restart.

    def launch(self) -> None:  # Start a clean browser.
        logger.info("Launching Chromium (headless=%s)", RUN_HEADLESS)  # Report.
        self.profile_directory = tempfile.TemporaryDirectory(
            ignore_cleanup_errors=True
        )  # Fresh profile.
        preferences_directory = (
            Path(self.profile_directory.name) / "Default"
        )  # Settings folder.
        preferences_directory.mkdir()  # Create it.
        preferences = {
            "plugins": {"always_open_pdf_externally": True}
        }  # Download PDFs, do not display them.
        (preferences_directory / "Preferences").write_text(
            json.dumps(preferences), encoding="utf-8"
        )  # Save it.
        self.playwright = (
            sync_playwright().start()
        )  # New driver, in case the old one died.
        self.context = (
            self.playwright.chromium.launch_persistent_context(  # Start Chromium.
                self.profile_directory.name,
                headless=RUN_HEADLESS,
                accept_downloads=True,  # Profile and downloads.
                timeout=PAGE_TIMEOUT_MILLISECONDS,  # Launch limit.
                args=["--blink-settings=imagesEnabled=false", "--disable-remote-fonts"],
            )
        )  # Skip needless requests.
        self.context.set_default_timeout(PAGE_TIMEOUT_MILLISECONDS)  # Element limit.
        self.context.set_default_navigation_timeout(
            PAGE_TIMEOUT_MILLISECONDS
        )  # Page load limit.
        self.context.on(
            "close", lambda closed_context: setattr(self, "is_alive", False)
        )  # Notice disconnects.
        self.context.on(
            "request",
            lambda request: logger.debug("Request: %s %s", request.method, request.url),
        )  # Log requests.
        self.context.on(
            "response",
            lambda response: logger.debug(
                "Response: %d %s", response.status, response.url
            ),
        )  # Log replies.
        self.context.on(
            "requestfailed",
            lambda request: logger.debug(
                "Request failed: %s %s", request.url, request.failure
            ),
        )  # Log errors.
        self.context.on(
            "console",
            lambda message: logger.debug(
                "Browser console [%s]: %s", message.type, message.text
            ),
        )  # Page messages.
        self.context.on(
            "weberror",
            lambda web_error: logger.debug("Page script error: %s", web_error.error),
        )  # Script errors.
        self.is_alive, self.documents_fetched = True, 0  # Ready.

    def get_page(self) -> Page:  # Return the working tab, repairing whatever is broken.
        if self.context is not None and (
            not self.is_alive or self.documents_fetched >= DOCUMENTS_PER_BROWSER
        ):  # Dead or old.
            self.restart(
                "browser closed" if not self.is_alive else "releasing memory"
            )  # Replace it.
        if self.context is None:  # No browser.
            self.launch()  # Start one.
        if self.page is None or self.page.is_closed():  # No usable tab.
            open_pages = [
                page for page in self.context.pages if not page.is_closed()
            ]  # Reuse the startup tab.
            self.page = (
                open_pages[0] if open_pages else self.context.new_page()
            )  # Or open one.
            self.page.on(
                "crash", lambda crashed_page: setattr(self, "page", None)
            )  # A crashed tab is replaced and closed next time.
            self.page.on(
                "framenavigated",
                lambda frame: (
                    logger.debug("URL changed: %s", frame.url)  # Log address changes...
                    if frame.parent_frame is None
                    else None
                ),
            )  # ...of the main page.
            logger.debug("Working tab ready")  # Report.
        for extra_page in self.context.pages:  # Popups waste memory.
            if extra_page != self.page:  # Not the working tab.
                logger.debug("Closing extra tab")  # Report.
                extra_page.close()  # Close it.
        return self.page  # Give it to the caller.

    def discard_page(
        self, reason: str
    ) -> None:  # Forget a bad tab; a new one is opened later.
        logger.warning("Discarding tab: %s", reason)  # Report.
        bad_page, self.page = self.page, None  # Forget it first.
        try:  # It may be unresponsive.
            if bad_page is not None and not bad_page.is_closed():  # Still open.
                bad_page.close()  # Close tab via public API.
        except Exception:  # Closing failed.
            logger.debug(
                "Tab could not be closed", exc_info=True
            )  # A restart will remove it.

    def restart(self, reason: str) -> None:  # Replace the whole browser.
        logger.warning("Restarting browser: %s", reason)  # Report.
        self.close()  # The next get_page launches again.

    def close(self) -> None:  # Release everything, even if parts are already dead.
        if self.context is not None:  # Browser exists.
            try:  # It may be dead or hung.
                self.context.close()  # Close context via public API.
                logger.info("Chromium closed")  # Report.
            except Exception:  # Any failure.
                logger.debug("Browser did not close cleanly", exc_info=True)  # Record.
        if self.playwright is not None:  # Driver exists.
            try:  # It may be dead.
                self.playwright.stop()  # Also removes any remaining browser.
            except Exception:  # Any failure.
                logger.debug(
                    "Playwright did not stop cleanly", exc_info=True
                )  # Record.
        if self.profile_directory is not None:  # Profile exists.
            self.profile_directory.cleanup()  # Delete it.
        self.playwright = self.context = self.page = self.profile_directory = (
            None  # Forget everything.
        )
        self.is_alive = False  # Nothing is running.


def wait_for_network() -> None:  # Pause during an outage.
    address = urlsplit(START_PAGE_URL)  # Host to test.
    port = address.port or (443 if address.scheme == "https" else 80)  # Its port.
    for wait_number in range(1, MAXIMUM_NETWORK_WAITS + 1):  # Bounded.
        try:  # A bare connection sends no HTTP request.
            socket.create_connection(
                (address.hostname, port), timeout=10
            ).close()  # Can the site be reached?
            return  # Network is available.
        except OSError as error:  # Not reachable.
            pause_seconds = min(
                15 * wait_number, MAXIMUM_TIMEOUT_SECONDS
            )  # Wait longer each time.
            logger.warning(
                "Network unavailable (%s); waiting %d seconds", error, pause_seconds
            )  # Report.
            time.sleep(pause_seconds)  # Wait.
    raise StopScraping("The network stayed unavailable")  # Give up; progress is saved.


def recover(
    session: BrowserSession, attempt_number: int, error: Exception
) -> None:  # Escalating repair.
    message = str(error)  # Error text.
    logger.warning(
        "Attempt %d/%d failed: %s", attempt_number, MAXIMUM_ATTEMPTS, message
    )  # Report.
    logger.debug("Traceback", exc_info=error)  # Details.
    if (
        "Connection closed" in message
    ):  # The Playwright driver died; further calls would freeze.
        restart_process("lost the Playwright driver")  # Only a new process recovers.
    if "HTTP 429" in message:  # The site asks for slower requests.
        logger.warning(
            "Rate limited; pausing %d seconds", MAXIMUM_TIMEOUT_SECONDS
        )  # Report.
        time.sleep(MAXIMUM_TIMEOUT_SECONDS)  # Back off.
    if re.search(
        r"ERR_(INTERNET|NAME_NOT|NETWORK|CONNECTION|TIMED_OUT|ADDRESS)", message
    ):  # Network trouble.
        wait_for_network()  # Wait until it returns.
    if attempt_number >= MAXIMUM_ATTEMPTS:  # No attempts left.
        return  # Nothing more to prepare.
    if re.search(r"has been closed|crash", message):  # Browser is gone.
        session.restart("browser or page was lost")  # Replace it now.
    elif attempt_number == MAXIMUM_ATTEMPTS - 1:  # Gentle retries did not work.
        session.restart("repeated failures")  # Last attempt gets a new browser.
    elif isinstance(error, PlaywrightTimeoutError):  # The tab may be stuck.
        session.discard_page("timeout")  # Try a new tab.
    time.sleep(2 * attempt_number)  # Short pause before retrying.


# ----------------------------------------------------------------------------
# Database
# ----------------------------------------------------------------------------
@contextmanager  # Used as "with transaction(connection)".
def transaction(connection: sqlite3.Connection):  # Several writes, all or nothing.
    connection.execute("BEGIN IMMEDIATE")  # Start.
    try:  # Caller's writes.
        yield  # Run them.
    except BaseException:  # Including Ctrl+C.
        connection.execute("ROLLBACK")  # Undo.
        raise  # Pass it on.
    connection.execute("COMMIT")  # Save.


def open_database() -> sqlite3.Connection:  # Open and lock the single database.
    logger.debug("Opening database %s", DATABASE_PATH)  # Report.
    connection = sqlite3.connect(
        DATABASE_PATH, isolation_level=None, timeout=5
    )  # Explicit transactions.
    try:  # Several things can be wrong with the file.
        connection.row_factory = sqlite3.Row  # Columns by name.
        connection.set_trace_callback(
            lambda statement: logger.debug("SQL: %s", statement)
        )  # Log statements.
        for pragma in (
            "locking_mode = EXCLUSIVE",
            "journal_mode = DELETE",
            "synchronous = FULL",
            "foreign_keys = ON",
        ):  # Settings.
            connection.execute(f"PRAGMA {pragma}")  # Apply.
        with transaction(connection):  # Takes the lock, so a second copy cannot run.
            for statement in TABLE_STATEMENTS:  # Layout.
                connection.execute(statement)  # Create what is missing.
        columns = [
            column["name"]
            for column in connection.execute("PRAGMA table_info(documents)")
        ]  # Check layout.
        if "created_at" in columns:  # Layout from a much earlier script.
            raise StopScraping(
                f"Delete the old database {DATABASE_PATH.name} and run again"
            )  # Clear instruction.
    except sqlite3.Error as error:  # Locked or damaged.
        connection.close()  # Release it.
        raise StopScraping(
            f"Cannot use {DATABASE_PATH.name}: {error}. Is another copy running?"
        ) from error  # Explain.
    return connection  # Ready.


def compact_url(full_url: str | None) -> str | None:  # Shorter stored form.
    return (
        full_url.removeprefix(STORED_URL_PREFIX) if full_url else None
    )  # Drop common prefix.


def expand_url(stored_url: str) -> str:  # Full address again.
    return (
        STORED_URL_PREFIX + stored_url if stored_url.startswith("/") else stored_url
    )  # Restore prefix.


def is_older_than(timestamp: int, days: int) -> bool:  # Age test.
    return timestamp <= time.time() - days * 86_400  # 86,400 seconds per day.


def find_document(connection, column_name: str, value):  # One row or None.
    return connection.execute(
        f"SELECT * FROM documents WHERE {column_name} = ?", (value,)
    ).fetchone()  # Column names are fixed.


def save_document(
    connection,
    document_url,
    status,
    resolved_pdf_url=None,
    normalized_filename=None,  # Insert or update.
    content_type=None,
    file_size_bytes=None,
    sha256_checksum=None,
    error_message=None,
) -> None:  # Details.
    connection.execute(  # One statement.
        "INSERT INTO documents VALUES (NULL, ?, ?, ?, ?, ?, ?, ?, ?, ?) ON CONFLICT(extracted_url) DO UPDATE SET "  # Upsert.
        "resolved_pdf_url = excluded.resolved_pdf_url, normalized_filename = excluded.normalized_filename, "  # Location.
        "content_type = excluded.content_type, file_size_bytes = excluded.file_size_bytes, "  # File facts.
        "sha256_checksum = excluded.sha256_checksum, download_status = excluded.download_status, "  # State.
        "error_message = excluded.error_message, updated_at = excluded.updated_at",  # History.
        (
            compact_url(document_url),
            compact_url(resolved_pdf_url),
            normalized_filename,
            content_type,  # Values.
            file_size_bytes,
            sha256_checksum,
            status,
            (error_message or "")[:MAXIMUM_ERROR_LENGTH] or None,
            int(time.time()),
        ),
    )  # More.
    logger.debug("Saved %s as %s", document_url, status.name)  # Report.


def save_combination(
    connection, root_family_id, doc_category_id, status, total_links_found, searched_at
) -> None:  # Progress.
    connection.execute(
        "INSERT INTO combination_runs VALUES (?, ?, ?, ?, ?) ON CONFLICT DO UPDATE SET "  # Upsert.
        "status = excluded.status, total_links_found = excluded.total_links_found, "  # State.
        "last_updated_at = excluded.last_updated_at",  # Search time.
        (root_family_id, doc_category_id, status, total_links_found, searched_at),
    )  # Values.


# ----------------------------------------------------------------------------
# Files
# ----------------------------------------------------------------------------
def is_valid_pdf_file(path: Path) -> bool:  # Reject missing, wrong or cut-off files.
    if not path.is_file():  # Missing.
        return False  # Not usable.
    with path.open("rb") as pdf_file:  # Read bytes.
        if pdf_file.read(5) != b"%PDF-":  # PDF signature.
            return False  # Not a PDF.
        pdf_file.seek(max(0, path.stat().st_size - 65_536))  # Jump near the end.
        return b"%%EOF" in pdf_file.read()  # A complete PDF ends with this marker.


def saved_file_matches(row) -> bool:  # Does the recorded file still exist intact?
    if row is None or not row["normalized_filename"]:  # No file recorded.
        return False  # No.
    path = DOWNLOAD_DIRECTORY / row["normalized_filename"]  # Location.
    result = is_valid_pdf_file(path) and row["file_size_bytes"] in (
        None,
        path.stat().st_size,
    )  # Intact and same size.
    logger.debug(
        "Local file check %s: %s",
        path.name,
        "present" if result else "missing or damaged",
    )  # Report.
    return result  # Answer.


def calculate_sha256(path: Path) -> bytes:  # Checksum.
    with path.open("rb") as pdf_file:  # Read bytes.
        return hashlib.file_digest(pdf_file, "sha256").digest()  # In chunks.


def build_normalized_filename(resolved_pdf_url: str) -> str:  # Safe filename.
    original_name = unquote(
        urlsplit(resolved_pdf_url).path.rstrip("/").split("/")[-1]
    ).lower()  # Last part.
    filename_stem = re.sub(
        r"[^a-z0-9]+", "_", original_name.removesuffix(".pdf")
    ).strip(
        "_"
    )  # Clean.
    filename = f"{filename_stem[:150].rstrip('_') or 'document'}.pdf"  # Limit length.
    logger.debug("Filename %s -> %s", original_name, filename)  # Report.
    return filename  # Result.


def choose_filename(
    connection, document_url: str, resolved_pdf_url: str
) -> str:  # Avoid collisions.
    base_filename = build_normalized_filename(resolved_pdf_url)  # Preferred.
    candidate_filename, suffix_number = base_filename, 0  # Start.
    while True:  # Until free.
        owner = find_document(
            connection, "normalized_filename", candidate_filename
        )  # Current user of the name.
        if (
            owner is None
            or owner["extracted_url"] == compact_url(document_url)  # Free or ours.
            or owner["resolved_pdf_url"] == compact_url(resolved_pdf_url)
        ):  # Or the same file.
            return candidate_filename  # Use it.
        suffix_number += 1  # Next number.
        candidate_filename = (
            f"{base_filename.removesuffix('.pdf')}_{suffix_number}.pdf"  # New name.
        )


def find_unrecorded_file(
    connection, document_url: str
) -> Path | None:  # Match a local file before using the network.
    address_path = urlsplit(document_url).path  # Path of the link.
    link_name = address_path.rstrip("/").split("/")[-1].lower()  # Last part.
    if address_path.lower().endswith(".pdf"):  # The link names the file itself.
        candidates = [
            DOWNLOAD_DIRECTORY / build_normalized_filename(document_url)
        ]  # Exact name.
    elif address_path.startswith("/lit/pdf/") and re.fullmatch(
        r"[a-z]{3,4}[a-z0-9]*\d", link_name
    ):  # Literature number.
        revision_name = re.compile(
            re.escape(link_name) + r"[a-z]?\.pdf"
        )  # Number plus optional revision letter.
        candidates = sorted(
            (
                path
                for path in DOWNLOAD_DIRECTORY.glob(
                    f"{link_name}*.pdf"
                )  # Local files...
                if revision_name.fullmatch(path.name)
            ),
            key=lambda path: (len(path.name), path.name),
            reverse=True,
        )  # ...newest first.
    else:  # The name cannot be predicted.
        return None  # Must ask the website.
    for path in candidates:  # Best match first.
        if (
            is_valid_pdf_file(path)
            and find_document(connection, "normalized_filename", path.name) is None
        ):  # Intact and unclaimed.
            return path  # Use it.
    return None  # No match.


# ----------------------------------------------------------------------------
# Documents
# ----------------------------------------------------------------------------
def start_pdf_download(
    page: Page, document_url: str
) -> Download:  # Follow a link until a file or a login page.
    downloads, login_requests = [], []  # Filled by the listeners.

    def watch_download(download) -> None:  # Catches the file.
        downloads.append(download)  # Remember it.

    def watch_request(request) -> None:  # Sees every redirect step.
        if (
            request.is_navigation_request() and request.frame.parent_frame is None
        ):  # Main page only.
            if urlsplit(request.url).hostname == LOGIN_HOST:  # Login portal.
                login_requests.append(request.url)  # Remember.

    page.on("download", watch_download)  # Catch the file.
    page.on("request", watch_request)  # Catch login redirects.
    try:  # Listeners are removed afterwards.
        logger.info("Navigating to %s", document_url)  # Report.
        try:  # A download makes goto raise.
            response = page.goto(document_url, wait_until="commit")  # Open the link.
            status = response.status if response else 200  # Reply code.
            if status in (401, 404, 410) and not login_requests:  # Permanent answers.
                raise SkipDocument(
                    "authentication required"
                    if status == 401
                    else f"removed (HTTP {status})"
                )  # Skip.
            if (
                status >= 400 and not login_requests
            ):  # Other errors, including 403 and 429.
                raise PlaywrightError(f"HTTP {status} for {document_url}")  # Retry.
        except PlaywrightError as error:  # Navigation error.
            if not login_requests and not re.search(
                "Download is starting|interrupted by another", str(error)
            ):  # Real.
                raise  # Pass it on.
        deadline = time.monotonic() + DOWNLOAD_START_TIMEOUT_SECONDS  # Wait limit.
        while (
            not downloads and not login_requests
        ):  # JavaScript redirects take a moment.
            if time.monotonic() > deadline:  # Nothing arrived.
                raise PlaywrightTimeoutError(
                    f"No download from {document_url}"
                )  # Retry.
            page.wait_for_timeout(200)  # Let events arrive.
        if login_requests:  # Restricted document.
            raise SkipDocument(
                "authentication required (redirected to login.ti.com)"
            )  # Never log in.
        return downloads[0]  # The file.
    finally:  # Always.
        page.remove_listener("download", watch_download)  # Detach.
        page.remove_listener("request", watch_request)  # Detach.


def discard_download(download: Download) -> None:  # Free temporary disk space.
    try:  # Cleanup must not fail the document.
        download.cancel()  # Stop it via public API.
        download.delete()  # Delete the temporary copy via public API.
    except Exception:  # Nothing to delete.
        logger.debug("Temporary download not removed", exc_info=True)  # Record.


def fetch_document(
    connection, page: Page, document_url: str
) -> DownloadStatus:  # One attempt.
    download = start_pdf_download(page, document_url)  # Follow redirects.
    try:  # The temporary copy is always removed.
        address = urlsplit(download.url)  # Final address.
        resolved_pdf_url = urlunsplit(
            (address.scheme, address.netloc, address.path, "", "")
        )  # No query.
        logger.info("Resolved PDF URL: %s", resolved_pdf_url)  # Report.
        for alias in connection.execute(
            "SELECT * FROM documents WHERE resolved_pdf_url = ? AND extracted_url != ? "  # Same file...
            "AND download_status = ?",
            (
                compact_url(resolved_pdf_url),  # ...already...
                compact_url(document_url),
                DownloadStatus.DOWNLOADED,
            ),
        ).fetchall():  # ...saved.
            if saved_file_matches(alias):  # Present.
                save_document(
                    connection,
                    document_url,
                    DownloadStatus.SKIPPED_DUPLICATE,
                    resolved_pdf_url,
                )  # Link them.
                return DownloadStatus.SKIPPED_DUPLICATE  # No second copy.
        normalized_filename = choose_filename(
            connection, document_url, resolved_pdf_url
        )  # Name.
        destination = DOWNLOAD_DIRECTORY / normalized_filename  # Path.
        if not is_valid_pdf_file(destination):  # No intact local copy.
            if (
                shutil.disk_usage(DOWNLOAD_DIRECTORY).free < MINIMUM_FREE_BYTES
            ):  # Disk nearly full.
                raise StopScraping("Not enough free disk space")  # Stop safely.
            partial_path = destination.with_suffix(".part")  # Temporary name.
            try:  # Remove leftovers on failure.
                logger.info("Downloading %s", destination.name)  # Report.
                download.save_as(partial_path)  # Save via public API.
                if not is_valid_pdf_file(partial_path):  # Wrong or incomplete.
                    with partial_path.open("rb") as partial_file:  # Look at it.
                        header = partial_file.read(1024)  # Start.
                    if header.startswith(b"%PDF-") or header.lstrip().startswith(
                        b"<"
                    ):  # Cut-off PDF or web page.
                        raise PlaywrightError(
                            "Download is incomplete or is a web page"
                        )  # Retry.
                    save_document(
                        connection,
                        document_url,
                        DownloadStatus.SKIPPED_NON_PDF,
                        resolved_pdf_url,  # Another format.
                        content_type=mimetypes.guess_type(download.suggested_filename)[
                            0
                        ],
                    )  # Its type.
                    return DownloadStatus.SKIPPED_NON_PDF  # Done.
                partial_path.replace(
                    destination
                )  # Atomic move; a good file is never half written.
            finally:  # Always.
                partial_path.unlink(missing_ok=True)  # Remove leftovers.
        record_saved_file(
            connection, document_url, destination, resolved_pdf_url
        )  # Remember it.
        return DownloadStatus.DOWNLOADED  # Success.
    finally:  # Always.
        discard_download(download)  # Remove the temporary copy.


def record_saved_file(
    connection, document_url: str, path: Path, resolved_pdf_url: str | None
) -> None:  # Mark as downloaded.
    with transaction(connection):  # Both writes together.
        connection.execute(
            "UPDATE documents SET normalized_filename = NULL, download_status = ? "  # An older alias...
            "WHERE normalized_filename = ? AND extracted_url != ?",  # ...gives up the name.
            (DownloadStatus.SKIPPED_DUPLICATE, path.name, compact_url(document_url)),
        )  # Values.
        save_document(
            connection,
            document_url,
            DownloadStatus.DOWNLOADED,
            resolved_pdf_url,
            path.name,  # Record.
            file_size_bytes=path.stat().st_size,
            sha256_checksum=calculate_sha256(path),
        )  # Integrity data.
    logger.info("Saved and recorded: %s", path.name)  # Report.


def is_already_handled(connection, row) -> bool:  # Decide from local data only.
    if row is None:  # Unknown link.
        return False  # Process it.
    if row["download_status"] == DownloadStatus.SKIPPED_NON_PDF:  # Never a PDF.
        return True  # Skip.
    if (
        row["download_status"] == DownloadStatus.SKIPPED_UNAVAILABLE
    ):  # Restricted or removed.
        return not is_older_than(
            row["updated_at"], REFRESH_AFTER_DAYS
        )  # Try again only monthly.
    if row["download_status"] == DownloadStatus.DOWNLOADED:  # Saved before.
        return saved_file_matches(row)  # The local file decides.
    if (
        row["download_status"] == DownloadStatus.SKIPPED_DUPLICATE
    ):  # Same file as another link.
        return any(
            saved_file_matches(owner)
            for owner in connection.execute(  # Is that file...
                "SELECT * FROM documents WHERE resolved_pdf_url = ? AND download_status = ?",  # ...still...
                (row["resolved_pdf_url"], DownloadStatus.DOWNLOADED),
            ).fetchall()
        )  # ...here?
    return False  # Discovered or failed.


def process_document(
    session, connection, document_url: str, run_state: dict
) -> DownloadStatus:  # One link with recovery.
    row = find_document(
        connection, "extracted_url", compact_url(document_url)
    )  # Cached record.
    if is_already_handled(connection, row):  # No network needed.
        logger.debug("Skipping, already handled: %s", document_url)  # Report.
        return DownloadStatus(row["download_status"])  # Saved state.
    link_path = urlsplit(document_url).path.lower()  # Path.
    if not (
        link_path.startswith(("/lit/pdf/", "/lit/gpn/")) or link_path.endswith(".pdf")
    ):  # Not a PDF link.
        save_document(
            connection,
            document_url,
            DownloadStatus.SKIPPED_NON_PDF,  # Record.
            content_type=mimetypes.guess_type(link_path)[0],
        )  # Likely type.
        return DownloadStatus.SKIPPED_NON_PDF  # Skip.
    local_path = find_unrecorded_file(
        connection, document_url
    )  # File saved without a record?
    if local_path is not None:  # Found one.
        logger.info(
            "Using existing local file %s for %s", local_path.name, document_url
        )  # Report.
        record_saved_file(
            connection,
            document_url,
            local_path,
            row["resolved_pdf_url"] if row else None,
        )  # Record.
        return DownloadStatus.DOWNLOADED  # No request made.
    if document_url in run_state["failed_urls"]:  # Already failed during this run.
        return DownloadStatus.FAILED  # Do not request it again.
    error_message = ""  # Last error.
    for attempt_number in range(1, MAXIMUM_ATTEMPTS + 1):  # Bounded retries.
        try:  # One attempt.
            time.sleep(PAUSE_BETWEEN_DOCUMENTS_SECONDS)  # Be polite.
            page = session.get_page()  # Healthy tab.
            page.goto("about:blank")  # Stop leftover scripts; no network.
            status = fetch_document(connection, page, document_url)  # Work.
            session.documents_fetched += 1  # Count for restarts.
            run_state["consecutive_failures"] = 0  # The site works.
            return status  # Done.
        except SkipDocument as reason:  # Restricted or removed.
            logger.info("Skipped %s: %s", document_url, reason)  # Report.
            save_document(
                connection,
                document_url,
                DownloadStatus.SKIPPED_UNAVAILABLE,
                error_message=str(reason),
            )  # Record.
            run_state["consecutive_failures"] = 0  # Not a failure.
            return DownloadStatus.SKIPPED_UNAVAILABLE  # Continue.
        except StopScraping:  # Deliberate stop.
            raise  # Do not retry.
        except Exception as error:  # Anything, including a dead Playwright driver.
            error_message = str(error)  # Keep it.
            recover(session, attempt_number, error)  # Repair.
    run_state["failed_urls"].add(document_url)  # Not again this run.
    run_state["failures"] += 1  # Affects exit code.
    run_state["consecutive_failures"] += 1  # Failure streak.
    save_document(
        connection, document_url, DownloadStatus.FAILED, error_message=error_message
    )  # Record.
    logger.error("Giving up on %s: %s", document_url, error_message)  # Report.
    if (
        run_state["consecutive_failures"] >= MAXIMUM_CONSECUTIVE_FAILURES
    ):  # Something systematic.
        raise StopScraping(
            f"{MAXIMUM_CONSECUTIVE_FAILURES} documents failed in a row"
        )  # Stop.
    return DownloadStatus.FAILED  # Continue.


# ----------------------------------------------------------------------------
# Catalog
# ----------------------------------------------------------------------------
def describe_selects(page: Page) -> list:  # What dropdowns does the page really have?
    try:  # The page may be mid-navigation.
        return page.evaluate(
            "() => [...document.querySelectorAll('select')].map(list => "
            "[list.id, list.name, list.disabled, list.options.length])"
        )  # Id, name, disabled, option count.
    except PlaywrightError:  # Could not look.
        return []  # Nothing to show.


def read_options(
    page: Page, selector: str, timeout_milliseconds: int = PAGE_TIMEOUT_MILLISECONDS
) -> list[tuple[str, str]]:  # Dropdown choices.
    page.wait_for_function(
        "selector => { const list = document.querySelector(selector); "  # Wait for...
        "return list && !list.disabled && list.options.length > 1; }",
        arg=selector,
        timeout=timeout_milliseconds,
    )  # ...real choices.
    options = page.evaluate(
        "selector => [...document.querySelector(selector).options]"  # The first matching list.
        ".filter(item => !item.disabled).map(item => [item.value, item.textContent.trim()])",
        selector,
    )  # Pairs; also works for a selector that lists several alternatives.
    return [
        (value, name) for value, name in options if value.isdigit()
    ]  # Drop the placeholder.


def choose_option(
    page: Page, selector: str, value: str
) -> None:  # Pick a dropdown value and run the page's handlers.
    dropdown = page.locator(selector).first  # The control.
    if dropdown.is_visible():  # Normal control.
        dropdown.select_option(value=value)  # Choose; runs the page's handler.
    else:  # Hidden by a custom control.
        dropdown.evaluate(
            "(list, value) => { list.value = value; "  # Set the value...
            "list.dispatchEvent(new Event('change', { bubbles: true })); }",
            value,
        )  # ...and notify.
    try:  # Dependent lists may reload in the background.
        page.wait_for_load_state("networkidle", timeout=10_000)  # Brief wait.
    except PlaywrightTimeoutError:  # Analytics never stop.
        logger.debug("Network still busy; continuing")  # Continue.


def read_dropdown(
    session,
    root_family_id: str | None,
    selector: str = TYPE_SELECTOR,
    doc_category_id: str | None = None,
) -> list[tuple[str, str]]:  # Read from the website.
    is_optional = selector != TYPE_SELECTOR  # Sub-families may not be offered.
    for attempt_number in range(1, MAXIMUM_ATTEMPTS + 1):  # Retries.
        try:  # One attempt.
            page = session.get_page()  # Tab.
            page.goto(START_PAGE_URL, wait_until="domcontentloaded")  # Form.
            if root_family_id is None:  # Group list.
                return read_options(page, GROUP_SELECTOR)  # Read it.
            read_options(page, GROUP_SELECTOR)  # Wait for the form.
            choose_option(page, GROUP_SELECTOR, root_family_id)  # Choose the group.
            if is_optional:  # The family list may depend on the document type too.
                if doc_category_id is not None:  # A type is known.
                    try:  # The type list fills in after the group is chosen.
                        read_options(
                            page, TYPE_SELECTOR, OPTIONAL_DROPDOWN_TIMEOUT_MILLISECONDS
                        )  # Wait for it.
                        choose_option(
                            page, TYPE_SELECTOR, doc_category_id
                        )  # Choose the type.
                    except PlaywrightTimeoutError:  # No type list.
                        logger.debug("Type list did not fill in; continuing")  # Go on.
                try:  # Wait briefly for the family list.
                    return read_options(
                        page, selector, OPTIONAL_DROPDOWN_TIMEOUT_MILLISECONDS
                    )  # Families.
                except PlaywrightTimeoutError:  # Not offered.
                    logger.warning(
                        "No sub-family dropdown appeared for group %s. Dropdowns on the page "
                        "(id, name, disabled, options): %s",
                        root_family_id,
                        describe_selects(page),
                    )  # Show what exists so the selector can be fixed.
                    return []  # Do not retry; the page simply has none.
            if page.locator(selector).count() == 0:  # The page has no such dropdown.
                logger.warning("Dropdown %s was not found", selector)  # Report.
                return []  # Nothing to read.
            return read_options(page, selector)  # Types.
        except Exception as error:  # Any failure.
            recover(session, attempt_number, error)  # Repair.
    return []  # Failed.


def discover_options(
    session, connection, root_family_id: str | None
) -> list[tuple[str, str]]:  # Cached dropdowns.
    parent_id = int(root_family_id or 0)  # 0 means the group list.
    cached = connection.execute(
        "SELECT * FROM catalog_options WHERE parent_id = ? ORDER BY position",
        (parent_id,),
    ).fetchall()  # Stored list.
    if cached and not is_older_than(
        cached[0]["discovered_at"], REFRESH_AFTER_DAYS
    ):  # Fresh enough.
        logger.debug("Using cached options for %d", parent_id)  # Report.
        return [
            (str(row["option_id"]), row["option_name"]) for row in cached
        ]  # No request.
    options = read_dropdown(session, root_family_id)  # Ask the website.
    if not options:  # Could not read.
        return [
            (str(row["option_id"]), row["option_name"]) for row in cached
        ]  # Old list is better than none.
    table_name = (
        "product_groups" if root_family_id is None else "document_types"
    )  # Name table.
    with transaction(connection):  # Replace as one change.
        connection.execute(
            "DELETE FROM catalog_options WHERE parent_id = ?", (parent_id,)
        )  # Old list.
        for position, (value, name) in enumerate(options):  # Each choice.
            connection.execute(
                "INSERT INTO catalog_options VALUES (?, ?, ?, ?, ?)",  # Cache it.
                (parent_id, value, name, position, int(time.time())),
            )  # Values.
            connection.execute(
                f"INSERT INTO {table_name} VALUES (?, ?) ON CONFLICT DO UPDATE SET "  # Name...
                f"{table_name[:-1]}_name = excluded.{table_name[:-1]}_name",
                (value, name),
            )  # ...record.
    return options  # Fresh list.


def load_results(
    session, root_family_id: str, family_id: str, doc_category_id: str
) -> tuple[list[str], int]:  # Links and TI's total.
    page = session.get_page()  # Tab.
    results_url = RESULTS_URL_TEMPLATE.format(
        root_family_id, doc_category_id, family_id
    )  # Complete list address.
    logger.info("Loading results %s", results_url)  # Report.
    response = page.goto(results_url, wait_until="domcontentloaded")  # Load once.
    if response is not None and response.status >= 400:  # Error page.
        raise PlaywrightError(
            f"HTTP {response.status} for results page"
        )  # Not an empty result.
    page.wait_for_load_state("load")  # Finish loading.
    title = page.title()  # Page title via public API.
    if (
        "/results" not in page.url or "access denied" in title.lower()
    ):  # Redirected or blocked.
        raise PlaywrightError(f"Unexpected results page: {page.url}")  # Retry.
    links = page.locator(DOCUMENT_LINK_SELECTOR)  # Links.
    try:  # May be none.
        links.first.wait_for(
            state="attached", timeout=FIRST_RESULT_TIMEOUT_MILLISECONDS
        )  # First one.
    except PlaywrightTimeoutError:  # None.
        return [], 0  # Empty.
    deadline = time.monotonic() + MAXIMUM_TIMEOUT_SECONDS  # Limit.
    previous_count, unchanged_checks = -1, 0  # Stability.
    while unchanged_checks < 3:  # Until stable.
        if time.monotonic() > deadline:  # Too long.
            raise PlaywrightTimeoutError(
                "Results list never stopped changing"
            )  # Never accept a partial list.
        current_count = links.count()  # Now.
        unchanged_checks = (
            unchanged_checks + 1 if current_count == previous_count else 0
        )  # Streak.
        previous_count = current_count  # Remember.
        page.wait_for_timeout(1_500)  # Poll.
    link_targets = links.evaluate_all(
        "items => items.map(item => item.getAttribute('href'))"
    )  # All addresses via public API.
    body_text = page.locator("body").inner_text()  # Visible text.
    counts = re.search(
        r"Showing\s+([\d,]+)\s+of\s+([\d,]+)\s+results", body_text
    )  # TI states when it cuts the list.
    shown_count, total_count = (
        (int(number.replace(",", "")) for number in counts.groups())
        if counts
        else (0, 0)
    )  # Numbers.
    document_urls = {}  # Ordered and unique.
    for link_target in link_targets:  # Each.
        try:  # One malformed link must not lose the page.
            address = urlsplit(urljoin(page.url, link_target.strip()))  # Absolute.
            host_name = address.hostname or ""  # Host.
        except ValueError:  # Malformed.
            logger.warning("Ignoring malformed link: %r", link_target)  # Report.
            continue  # Next.
        if (
            host_name == ALLOWED_DOMAIN or host_name.endswith("." + ALLOWED_DOMAIN)
        ) and address.path.startswith(
            "/lit/"
        ):  # TI literature.
            is_pdf_path = address.path.startswith(
                "/lit/pdf/"
            ) or address.path.lower().endswith(
                ".pdf"
            )  # PDF address.
            query = (
                "" if is_pdf_path else address.query
            )  # Tracking queries cause duplicates.
            document_url = urlunsplit(
                (DOCUMENT_URL_SCHEME, address.netloc, address.path, query, "")
            )  # Normal form.
            document_urls[document_url] = None  # Once.
            logger.debug("Discovered: %s", document_url)  # Report.
    missing_count = max(0, total_count - shown_count)  # Documents the page left out.
    if (
        missing_count == 0 and len(document_urls) >= LIKELY_RESULT_CAP
    ):  # Text not found.
        logger.warning(
            "%d links and no readable total; assuming TI cut the list off",
            len(document_urls),
        )  # Report.
        missing_count = 1  # Forces the sub-family search; a shortfall is reported.
    return (
        list(document_urls),
        len(document_urls) + missing_count,
    )  # Links and the full total.


def collect_links(
    session, root_family_id: str, doc_category_id: str, run_state: dict
) -> list[str]:  # Whole search.
    document_urls, total_count = load_results(
        session, root_family_id, root_family_id, doc_category_id
    )  # Whole group.
    if total_count <= len(document_urls):  # Nothing was cut off.
        return document_urls  # Done.
    logger.warning(
        "TI shows only %d of %d results; searching each sub-family",
        len(document_urls),
        total_count,
    )  # Report.
    found = dict.fromkeys(document_urls)  # Ordered and unique.
    families = read_dropdown(
        session, root_family_id, FAMILY_SELECTOR, doc_category_id
    )  # Narrower searches; empty if the page offers none.
    for family_id, family_name in families:  # Each sub-family.
        if family_id == root_family_id:  # The whole group is already read.
            continue  # Skip.
        logger.info("Searching sub-family %s", family_name)  # Progress.
        try:  # One sub-family must not lose the others.
            found.update(
                dict.fromkeys(
                    load_results(session, root_family_id, family_id, doc_category_id)[0]
                )
            )  # Merge.
        except Exception as error:  # Any failure.
            logger.warning("Sub-family %s failed: %s", family_name, error)  # Report.
            run_state["incomplete"].append(
                f"group {root_family_id}, type {doc_category_id}: sub-family {family_name} failed"
            )  # Remember.
    if len(found) < total_count:  # Some are still out of reach.
        message = f"group {root_family_id}, type {doc_category_id}: found {len(found)} of {total_count}"  # Describe.
        logger.warning("Incomplete results for %s", message)  # Report now.
        run_state["incomplete"].append(message)  # And again at the end.
    return list(found)  # Everything reachable.


def process_combination(
    session, connection, root_family_id, doc_category_id, run_state: dict
) -> None:  # One pair.
    previous = connection.execute(
        "SELECT * FROM combination_runs WHERE root_family_id = ? AND doc_category_id = ?",  # Progress.
        (root_family_id, doc_category_id),
    ).fetchone()  # Row.
    if previous:  # Seen before.
        refresh_days = (
            EMPTY_REFRESH_AFTER_DAYS
            if previous["status"] == CombinationStatus.EMPTY
            else REFRESH_AFTER_DAYS
        )  # Age limit.
    is_recent = previous is not None and not is_older_than(
        previous["last_updated_at"], refresh_days
    )  # Fresh?
    if is_recent and previous["status"] in (
        CombinationStatus.COMPLETED,
        CombinationStatus.EMPTY,
    ):  # Done.
        logger.debug(
            "Combination already done: %s/%s", root_family_id, doc_category_id
        )  # Report.
        return  # Nothing to do.
    if is_recent and previous["total_links_found"]:  # Interrupted or partly failed.
        document_urls = [
            expand_url(row["extracted_url"])
            for row in connection.execute(  # Restore links...
                "SELECT extracted_url FROM documents JOIN document_categories_map USING (document_id) "  # ...from...
                "WHERE root_family_id = ? AND doc_category_id = ? ORDER BY document_id",
                (root_family_id, doc_category_id),
            )
        ]  # ...SQLite.
        searched_at = previous["last_updated_at"]  # Keep the original search time.
        logger.info(
            "Resuming with %d stored links; no search needed", len(document_urls)
        )  # Report.
    else:  # Must search.
        for attempt_number in range(1, MAXIMUM_ATTEMPTS + 1):  # Retries.
            try:  # One attempt.
                document_urls = collect_links(
                    session, root_family_id, doc_category_id, run_state
                )  # Search.
                break  # Success.
            except Exception as error:  # Any failure.
                recover(session, attempt_number, error)  # Repair.
        else:  # Every attempt failed.
            run_state["failures"] += 1  # Report in exit code.
            run_state["consecutive_failures"] += 1  # Streak.
            if (
                run_state["consecutive_failures"] >= MAXIMUM_CONSECUTIVE_FAILURES
            ):  # Site unusable.
                raise StopScraping("Searches and downloads keep failing")  # Stop.
            return  # Try this pair next run.
        searched_at = int(time.time())  # Search time.
        with transaction(connection):  # Save the whole list at once.
            for document_url in document_urls:  # Each link.
                connection.execute(
                    "INSERT OR IGNORE INTO documents (extracted_url, download_status, updated_at) "  # New only.
                    "VALUES (?, ?, ?)",
                    (compact_url(document_url), DownloadStatus.DISCOVERED, searched_at),
                )  # Values.
                connection.execute(
                    "INSERT OR IGNORE INTO document_categories_map SELECT document_id, ?, ? "  # Mapping.
                    "FROM documents WHERE extracted_url = ?",  # By address.
                    (root_family_id, doc_category_id, compact_url(document_url)),
                )  # Values.
            save_combination(
                connection,
                root_family_id,
                doc_category_id,
                CombinationStatus.IN_PROGRESS,  # Checkpoint.
                len(document_urls),
                searched_at,
            )  # Count and time.
    has_failure = False  # Any retry needed?
    for document_number, document_url in enumerate(document_urls, start=1):  # Each.
        logger.info(
            "Document %d of %d", document_number, len(document_urls)
        )  # Progress.
        if (
            process_document(session, connection, document_url, run_state)
            == DownloadStatus.FAILED
        ):  # Failed.
            has_failure = True  # Retry later.
    status = (
        CombinationStatus.FAILED
        if has_failure  # Unfinished...
        else CombinationStatus.COMPLETED if document_urls else CombinationStatus.EMPTY
    )  # ...or finished.
    save_combination(
        connection,
        root_family_id,
        doc_category_id,
        status,
        len(document_urls),
        searched_at,
    )  # Record.
    logger.info(
        "Combination %s/%s: %s", root_family_id, doc_category_id, status.name
    )  # Report.


def reopen_combinations_with_missing_files(
    connection,
) -> None:  # Local check at startup.
    for row in connection.execute(
        "SELECT * FROM documents WHERE download_status = ?",
        (DownloadStatus.DOWNLOADED,),
    ).fetchall():  # Saved ones.
        if not saved_file_matches(row):  # Deleted or damaged.
            connection.execute(
                "UPDATE combination_runs SET status = ? WHERE (root_family_id, doc_category_id) IN "  # Redo...
                "(SELECT root_family_id, doc_category_id FROM document_categories_map WHERE document_id = ?)",  # ...its pairs.
                (CombinationStatus.FAILED, row["document_id"]),
            )  # Values.


def run_catalog(
    session, connection, run_state: dict
) -> None:  # All groups, all types, in order.
    product_groups = discover_options(session, connection, None)  # Groups.
    if not product_groups:  # None.
        raise StopScraping("Could not read the product group list")  # Stop.
    for group_number, (root_family_id, group_name) in enumerate(
        product_groups, start=1
    ):  # Outer loop.
        logger.info(
            "Product group %d/%d: %s", group_number, len(product_groups), group_name
        )  # Progress.
        document_types = discover_options(session, connection, root_family_id)  # Types.
        if not document_types:  # Failed.
            run_state["failures"] += 1  # Do not report success.
        for type_number, (doc_category_id, type_name) in enumerate(
            document_types, start=1
        ):  # Inner loop.
            logger.info(
                "Document type %d/%d: %s", type_number, len(document_types), type_name
            )  # Progress.
            try:  # One pair must not stop the rest.
                process_combination(
                    session, connection, root_family_id, doc_category_id, run_state
                )  # Work.
            except StopScraping:  # Deliberate.
                raise  # Pass on.
            except Exception:  # Unexpected.
                logger.exception(
                    "Combination failed: %s/%s", root_family_id, doc_category_id
                )  # Report.
                run_state["failures"] += 1  # Count.


def request_stop(signal_number, frame) -> None:  # Treat "terminate" like Ctrl+C.
    raise KeyboardInterrupt  # Runs the normal cleanup.


def main() -> None:  # Entry point.
    handler = ActivityHandler()  # Console only.
    handler.setFormatter(
        RedactingFormatter("%(asctime)s - %(levelname)s - %(funcName)s - %(message)s")
    )  # Layout.
    logging.basicConfig(
        level=logging.DEBUG, handlers=[handler], force=True
    )  # Debug level.
    signal.signal(signal.SIGTERM, request_stop)  # Clean stop on kill.
    threading.Thread(
        target=watch_for_stall, args=(handler,), daemon=True
    ).start()  # Detect freezes.
    logger.info("Scraper starting")  # Report.
    run_state = {
        "failures": 0,
        "consecutive_failures": 0,
        "failed_urls": set(),
        "incomplete": [],
    }  # Run counters.
    session, connection, exit_code = (
        BrowserSession(),
        None,
        1,
    )  # Browser starts only when needed.
    try:  # Cleanup is guaranteed.
        DOWNLOAD_DIRECTORY.mkdir(parents=True, exist_ok=True)  # PDF folder.
        connection = open_database()  # Database and single-copy lock.
        for leftover_path in DOWNLOAD_DIRECTORY.glob("*.part"):  # From a crash.
            logger.debug("Deleting partial file %s", leftover_path.name)  # Report.
            leftover_path.unlink()  # Delete.
        reopen_combinations_with_missing_files(connection)  # Repair progress.
        run_catalog(session, connection, run_state)  # Work.
        exit_code = 1 if run_state["failures"] else 0  # Honest result.
    except KeyboardInterrupt:  # Stopped by the user or system.
        logger.warning("Interrupted; run again to resume")  # Report.
        exit_code = 130  # Standard code.
    except StopScraping as error:  # Deliberate stop.
        logger.error("Stopping: %s", error)  # Reason.
    except Exception:  # Unforeseen.
        logger.exception("Unexpected error")  # Details.
    finally:  # Always.
        session.close()  # Browser.
        if connection is not None:  # Opened.
            connection.close()  # Releases the lock.
        for message in run_state["incomplete"]:  # Cut-off searches.
            logger.warning("Not all documents could be listed: %s", message)  # Remind.
        logger.info(
            "Finished with %d failures, exit code %d", run_state["failures"], exit_code
        )  # Summary.
    sys.exit(exit_code)  # Exit.


if __name__ == "__main__":  # Run directly.
    main()  # Start.
