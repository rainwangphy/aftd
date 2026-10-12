"""The literature corpus: the papers and lecture notes the Proposer reads.

Why this exists
---------------
A statement the Proposer invents from memory tends to be *a* true statement
rather than *the* statement a researcher in the field would recognise: the
hypotheses drift, the constant is different, the definition is a private variant
that no textbook uses. A knowledge base full of those is technically correct and
practically useless, because nobody can map it onto what they already know.

So the Proposer works from sources. Each topic in the curriculum carries a list
of canonical references, and this module gives the agents a small, offline,
greppable corpus of those references to read before they write Lean.

The corpus is plain text under `papers/<topic-or-domain>/<slug>.md`, each file
opening with a `---` header block:

    ---
    title: The Complexity of Theorem-Proving Procedures
    authors: Stephen A. Cook
    source: STOC 1971
    url: https://doi.org/10.1145/800157.805047
    topics: np_completeness, complexity_basics
    ---

Anything with a `.md`, `.txt` or `.tex` suffix is indexed; the header is
optional. `aftd papers add` populates it from arXiv or from local files, and
dropping a hand-written summary in by hand works just as well.
"""

from __future__ import annotations

import html
import re
import time
import urllib.error
import urllib.request
from dataclasses import dataclass
from pathlib import Path

from .retrieval import _file_list, scan

_SUFFIXES = (".md", ".txt", ".tex")
_HEADER = re.compile(r"\A---\s*\n(.*?)\n---\s*\n", re.DOTALL)
_ARXIV_ID = re.compile(
    r"(\d{4}\.\d{4,5}(?:v\d+)?|[a-z-]+(?:\.[A-Z]{2})?/\d{7}(?:v\d+)?)"
)
_USER_AGENT = "aftd/0.1 (autoformalization corpus builder)"


@dataclass
class Paper:
    path: str  # relative to the corpus root, e.g. "tcs/cook-1971.md"
    title: str = ""
    authors: str = ""
    source: str = ""
    url: str = ""
    topics: tuple[str, ...] = ()
    lines: int = 0

    def cite(self) -> str:
        bits = [b for b in (self.authors, self.title, self.source) if b]
        return ", ".join(bits) or self.path

    def summary(self) -> str:
        head = f"{self.path}  ({self.lines} lines)"
        body = f"    {self.title or '(untitled)'}"
        if self.authors:
            body += f" -- {self.authors}"
        tail = "    " + " ".join(
            x for x in (self.source, self.url, ",".join(self.topics)) if x
        )
        return "\n".join(p for p in (head, body, tail.rstrip()) if p.strip())


def _parse_header(text: str) -> dict[str, str]:
    m = _HEADER.match(text)
    if not m:
        return {}
    out: dict[str, str] = {}
    for line in m.group(1).splitlines():
        if ":" in line:
            k, _, v = line.partition(":")
            out[k.strip().lower()] = v.strip()
    return out


class Corpus:
    """A read-only view of `papers/`, plus the ingest side used by the CLI."""

    def __init__(self, root: Path):
        self.root = Path(root)

    # ------------------------------------------------------------- indexing
    def papers(self, topic: str | None = None) -> list[Paper]:
        if not self.root.exists():
            return []
        out: list[Paper] = []
        for p in sorted(self.root.rglob("*")):
            if not p.is_file() or p.suffix not in _SUFFIXES:
                continue
            try:
                text = p.read_text(errors="replace")
            except OSError:
                continue
            h = _parse_header(text)
            topics = tuple(
                t.strip() for t in h.get("topics", "").split(",") if t.strip()
            )
            paper = Paper(
                path=str(p.relative_to(self.root)),
                title=h.get("title", "") or p.stem.replace("-", " "),
                authors=h.get("authors", ""),
                source=h.get("source", ""),
                url=h.get("url", ""),
                topics=topics,
                lines=text.count("\n") + 1,
            )
            if topic and topic not in paper.topics and topic not in paper.path:
                continue
            out.append(paper)
        return out

    def is_empty(self) -> bool:
        return not self.papers()

    # ------------------------------------------------------------ agent API
    def index(self, topic: str | None = None) -> str:
        papers = self.papers(topic)
        if not papers:
            return (
                f"The paper corpus at {self.root} holds nothing"
                + (f" for topic '{topic}'" if topic else "")
                + ". Work from the reference list in the task prompt instead, and "
                "say in `source` which reference each statement comes from. "
                "(A human can add papers with `python3 -m aftd papers add`.)"
            )
        return "\n".join(p.summary() for p in papers)

    def search(
        self, pattern: str, *, path_glob: str | None = None, max_results: int = 25
    ) -> str:
        try:
            hits = scan(
                self.root,
                pattern,
                max_results=max_results,
                path_glob=path_glob,
                suffixes=_SUFFIXES,
                prefix="",
                flags=re.MULTILINE | re.IGNORECASE,
                one_hit_per_line=True,
            )
        except ValueError as e:
            return str(e)
        if not hits:
            return (
                f"No match for /{pattern}/ in the paper corpus"
                + (f" (paths matching {path_glob})" if path_glob else "")
                + ". Try a looser pattern, or `paper_index` to see what is there."
            )
        return "\n".join(h.format() for h in hits)

    def read(self, rel_path: str, start: int = 1, count: int = 150) -> str:
        p = (self.root / rel_path).resolve()
        try:
            p.relative_to(self.root.resolve())
        except ValueError:
            return "Refused: path escapes the paper corpus."
        if not p.is_file():
            return f"No such paper: {rel_path}. Use `paper_index` to list them."
        lines = p.read_text(errors="replace").splitlines()
        start = max(1, start)
        chunk = lines[start - 1 : start - 1 + max(1, min(count, 500))]
        if not chunk:
            return f"{rel_path} has {len(lines)} lines; nothing at line {start}."
        body = "\n".join(f"{start + i:5d}| {l}" for i, l in enumerate(chunk))
        return (
            f"{rel_path} (lines {start}-{start + len(chunk) - 1} of {len(lines)})\n"
            f"{body}"
        )

    # --------------------------------------------------------------- ingest
    def add_text(
        self,
        text: str,
        *,
        slug: str,
        subdir: str = "",
        title: str = "",
        authors: str = "",
        source: str = "",
        url: str = "",
        topics: str = "",
    ) -> Path:
        dest = self.root / (subdir or "") / f"{_slugify(slug)}.md"
        dest.parent.mkdir(parents=True, exist_ok=True)
        header = "\n".join(
            f"{k}: {v}"
            for k, v in (
                ("title", title),
                ("authors", authors),
                ("source", source),
                ("url", url),
                ("topics", topics),
                ("added", time.strftime("%Y-%m-%d")),
            )
            if v
        )
        dest.write_text(f"---\n{header}\n---\n\n{text.strip()}\n")
        # The file listing behind `search` is cached; without this a paper
        # added mid-run (`paper_fetch`, the scout) cannot be searched.
        _file_list.cache_clear()
        return dest


def _slugify(s: str, limit: int = 70) -> str:
    s = re.sub(r"[^A-Za-z0-9]+", "-", s.strip().lower()).strip("-")
    return (s or "paper")[:limit].rstrip("-")


# ------------------------------------------------------------------- arXiv
@dataclass
class ArxivPaper:
    arxiv_id: str
    title: str
    authors: str
    abstract: str
    body: str = ""

    @property
    def text(self) -> str:
        parts = ["## Abstract", self.abstract]
        if self.body:
            parts += ["", "## Full text (extracted from arXiv)", self.body]
        return "\n".join(parts)


def _retry_wait(retry_after: str | None, attempt: int, backoff: float, cap: float) -> float:
    """Seconds to wait before retry `attempt` (0-based): the server's
    Retry-After when it gives one in seconds, else doubling from `backoff`."""
    try:
        wait = float(retry_after) if retry_after else backoff * 2**attempt
    except ValueError:
        wait = backoff * 2**attempt
    return max(0.0, min(cap, wait))


def _get(
    url: str,
    timeout: float = 30.0,
    retries: int = 3,
    backoff: float = 5.0,
    max_wait: float = 300.0,
) -> str:
    """Fetch a URL, backing off on the rate limit.

    arXiv throttles per IP and answers a burst with 429 rather than a queue, so
    a shared machine hits it easily. Backing off and saying so beats a bare
    timeout, which reads like the network is down. A throttled IP stays
    throttled for minutes, so an unattended caller (the scout) passes a long
    `backoff`; an interactive one keeps the short default.
    """
    last = ""
    for attempt in range(retries):
        req = urllib.request.Request(url, headers={"User-Agent": _USER_AGENT})
        retry_after = None
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                body = r.read().decode("utf-8", errors="replace")
            if "Rate exceeded" in body[:200]:
                raise urllib.error.HTTPError(url, 429, "Rate exceeded", None, None)
            return body
        except urllib.error.HTTPError as e:
            last = f"HTTP {e.code} {e.reason}"
            if e.code not in (429, 503):
                raise
            retry_after = e.headers.get("Retry-After") if e.headers else None
        except (urllib.error.URLError, TimeoutError, OSError) as e:
            last = f"{type(e).__name__}: {e}"
        if attempt < retries - 1:
            time.sleep(_retry_wait(retry_after, attempt, backoff, max_wait))
    raise RuntimeError(
        f"could not fetch {url} ({last}). arXiv rate-limits by IP -- wait a "
        f"minute and try again, or add the paper with `aftd papers add-file`."
    )


def _pdf_text(aid: str) -> str:
    """The PDF's text, when no HTML rendering exists and an extractor is installed.

    `pypdf` (pure Python) or poppler's `pdftotext`; neither is a dependency, so
    without them a paper with no HTML is kept as its abstract alone.
    """
    try:
        req = urllib.request.Request(
            f"https://arxiv.org/pdf/{aid}", headers={"User-Agent": _USER_AGENT}
        )
        with urllib.request.urlopen(req, timeout=90) as r:
            data = r.read()
    except Exception:
        return ""
    text = ""
    try:
        import io

        from pypdf import PdfReader

        text = "\n".join(
            (page.extract_text() or "") for page in PdfReader(io.BytesIO(data)).pages
        )
    except Exception:
        import shutil
        import subprocess

        if shutil.which("pdftotext"):
            r = subprocess.run(
                ["pdftotext", "-layout", "-", "-"], input=data, capture_output=True
            )
            text = r.stdout.decode("utf-8", errors="replace") if r.returncode == 0 else ""
    text = re.sub(r"[ \t\xa0]+", " ", text)
    text = re.sub(r"\n\s*\n\s*\n+", "\n\n", text).strip()
    return text if len(text) > 4000 else ""


def _detag(markup: str) -> str:
    """HTML/XML to readable text. Crude on purpose -- the agents grep this."""
    # LaTeXML keeps each formula's source in `alttext`. Without it a sentence
    # like "does the bound hold for all $n \ge 3$?" reads "for all ?".
    markup = re.sub(
        r'(?is)<math\b[^>]*?\balttext="([^"]*)"[^>]*>.*?</math>',
        lambda m: f" ${html.unescape(m.group(1)).strip()}$ ",
        markup,
    )
    markup = re.sub(r"(?is)<(script|style|math)\b.*?</\1>", " ", markup)
    markup = re.sub(r"(?i)</(p|div|section|h[1-6]|li|tr)>", "\n", markup)
    markup = re.sub(r"(?i)<(br|hr)\s*/?>", "\n", markup)
    markup = re.sub(r"(?i)<h([1-6])[^>]*>", r"\n\n### ", markup)
    text = re.sub(r"<[^>]+>", " ", markup)
    text = html.unescape(text)
    text = re.sub(r"[ \t\xa0]+", " ", text)
    return re.sub(r"\n\s*\n\s*\n+", "\n\n", text).strip()


def _clean(s: str) -> str:
    return re.sub(r"\s+", " ", html.unescape(s)).strip()


def _meta_from_api(aid: str) -> tuple[str, str, str]:
    feed = _get(
        f"https://export.arxiv.org/api/query?id_list={aid}&max_results=1",
        timeout=20.0,
        retries=2,
    )
    entry = re.search(r"(?s)<entry>(.*?)</entry>", feed)
    if not entry:
        raise ValueError(f"arXiv has no record for {aid}")
    e = entry.group(1)

    def field_of(tag: str) -> str:
        mm = re.search(rf"(?s)<{tag}>(.*?)</{tag}>", e)
        return _clean(mm.group(1)) if mm else ""

    authors = ", ".join(
        _clean(a) for a in re.findall(r"(?s)<author>\s*<name>(.*?)</name>", e)
    )
    return field_of("title"), authors, field_of("summary")


def _meta_from_abs(aid: str) -> tuple[str, str, str]:
    """The abstract page as a fallback: it carries the same citation metadata.

    `export.arxiv.org/api` throttles hard per IP, and on a shared machine it is
    often the only part of arXiv that is unreachable. The abs page is served
    from the main site and usually still answers.
    """
    page = _get(f"https://arxiv.org/abs/{aid}", timeout=30.0, retries=2)

    def meta(name: str) -> list[str]:
        return [
            _clean(v)
            for v in re.findall(rf'<meta[^>]+name="{name}"[^>]+content="([^"]*)"', page)
        ]

    title = (meta("citation_title") or [""])[0]
    if not title:
        raise ValueError(f"arXiv has no record for {aid}")
    return (
        title,
        ", ".join(meta("citation_author")),
        (meta("citation_abstract") or [""])[0],
    )


# After the API refuses once, the next papers go straight to the abs page for
# this long: each refused call costs its retries, and a throttled IP stays so.
_API_COOLDOWN = 600.0
_api_down_until = 0.0


def fetch_arxiv(ident: str, *, full_text: bool = True,
                meta: tuple[str, str, str] | None = None) -> ArxivPaper:
    """Metadata (always) and HTML full text (when arXiv has it) for one paper.

    `meta` -- title, authors, abstract -- when the caller has them already (the
    scout, from the feed): then nothing is asked of the API."""
    m = _ARXIV_ID.search(ident)
    if not m:
        raise ValueError(f"not an arXiv id or URL: {ident!r}")
    aid = m.group(1)
    global _api_down_until
    if meta:
        title, authors, abstract = meta
    elif time.monotonic() < _api_down_until:
        title, authors, abstract = _meta_from_abs(aid)
    else:
        try:
            title, authors, abstract = _meta_from_api(aid)
        except Exception as api_error:
            if isinstance(api_error, RuntimeError):  # throttled or unreachable
                _api_down_until = time.monotonic() + _API_COOLDOWN
            try:
                title, authors, abstract = _meta_from_abs(aid)
            except Exception:
                raise api_error from None
    body = ""
    if full_text:
        for url in (
            f"https://arxiv.org/html/{aid}",
            f"https://ar5iv.labs.arxiv.org/html/{aid}",
        ):
            try:
                raw = _get(url, timeout=60.0, retries=2)
            except Exception:
                continue  # metadata alone is still worth having
            # Only a LaTeXML rendering is the paper. A paper without one is
            # answered with its abstract page (ar5iv redirects there), which is
            # long enough to pass for a body and holds nothing but the abstract.
            if "ltx_" not in raw:
                continue
            body = _detag(raw)
            if len(body) > 4000:
                break
            body = ""
        if not body:
            body = _pdf_text(aid)
    return ArxivPaper(
        arxiv_id=aid, title=title, authors=authors, abstract=abstract, body=body
    )
