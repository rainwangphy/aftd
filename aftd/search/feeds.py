"""New papers, by day: arXiv categories and conference proceedings.

The scout reads what appeared since its last run, from arXiv's OAI-PMH
interface: the records announced in the window, in the archive groups of the
configured categories (`cs`, `econ`, `math`), with their categories and
comments. OAI-PMH is arXiv's interface for harvesting and has answered while
the search API refused (`Rate exceeded.` for hours, from arXiv's side). It
carries no full text, and needs none: the scout fetches each paper it reads
from arxiv.org itself (HTML, ar5iv, PDF -- `literature.fetch_arxiv`). From
the same records it finds both kinds of paper:

* **categories** -- `cat:cs.GT` and friends, restricted to a submission-date
  window. This is the daily stream.
* **venues** -- proceedings papers are almost all on arXiv too, and the authors
  say where they appeared in the comment field ("Full version of the EC 2026
  paper", "to appear in SODA 2027"). So a venue is a set of comment phrases,
  searched with `co:` and the year. DBLP sits behind a bot challenge and
  OpenAlex files each year's proceedings as a separate, patchily covered
  source; the comment field is the one that works every day.

When OAI-PMH fails, the search API stands in: the category query, then all
venues as one query, each paper's venues read back off its comment (a dozen
queries in a row is what got the scout a wall of 429s). When the category
query is refused too, the announcement list from rss.arxiv.org (a third
service) stands in for it; it is rebuilt at midnight US Eastern, so before
that it holds the previous announcement.

arXiv announces a paper a day or so after it is submitted, and a weekend can
stretch that. So the window is "the last few days", not "since the last run",
and the scout skips anything it has already read (`scouted_papers`).
"""

from __future__ import annotations

import datetime as dt
import html
import re
import time
import urllib.parse
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from typing import Callable, Iterable

from .literature import _get

API = "https://export.arxiv.org/api/query"
OAI = "https://oaipmh.arxiv.org/oai"
RSS = "https://rss.arxiv.org/atom/"
# The archive groups that are OAI sets of their own; any other archive
# (quant-ph, hep-th, ...) is a set under `physics`.
OAI_GROUPS = ("cs", "econ", "eess", "math", "q-bio", "q-fin", "stat")
_OAI_NS = {"o": "http://www.openarchives.org/OAI/2.0/", "r": "http://arxiv.org/OAI/arXivRaw/"}
PAGE = 200
# arXiv asks API clients for three seconds between calls.
PAUSE = 3.0
# The scout runs unattended, so on a 429 it can afford to wait the throttle
# out: 30 s doubling to 5 min, about 12 minutes before a query is given up.
RETRIES = 6
BACKOFF = 30.0

# Phrases that mark a passage where a paper says what it leaves open. Matched
# case-insensitively; the scout reads a window around each hit.
_CUE = re.compile(
    r"open (?:problem|question)s?"
    r"|conjectur\w*"
    r"|remains? (?:open|unknown|unclear|unresolved)"
    r"|(?:is|are) (?:still )?(?:open|unknown|not known)"
    r"|we (?:do not|don't|did not) know"
    r"|(?:it is|it's) (?:not known|unknown|unclear|an open)"
    r"|(?:we )?leave (?:\w+ ){0,4}(?:open|for future)"
    r"|left open"
    r"|future (?:work|research|directions?)"
    r"|(?:natural|interesting|intriguing) (?:open )?(?:question|direction|problem)"
    r"|(?:not|un)resolved",
    re.IGNORECASE,
)


@dataclass
class FeedEntry:
    arxiv_id: str  # without version
    title: str
    authors: str
    abstract: str
    published: str  # YYYY-MM-DD
    categories: tuple[str, ...] = ()
    comment: str = ""
    via: list[str] = field(default_factory=list)

    def blurb(self, limit: int = 1200) -> str:
        cats = ",".join(self.categories)
        comment = f"\n  comment: {self.comment}" if self.comment else ""
        abstract = self.abstract if len(self.abstract) <= limit else self.abstract[:limit] + " ..."
        return f"[{self.arxiv_id}] {self.title}  ({cats}){comment}\n  {abstract}"


def _clean(s: str) -> str:
    return re.sub(r"\s+", " ", html.unescape(s)).strip()


def parse_feed(xml: str) -> list[FeedEntry]:
    """The entries of one arXiv Atom response."""
    out = []
    for e in re.findall(r"(?s)<entry>(.*?)</entry>", xml):

        def tag(name: str) -> str:
            m = re.search(rf"(?s)<{name}[^>]*>(.*?)</{name}>", e)
            return _clean(m.group(1)) if m else ""

        m = re.search(r"arxiv\.org/abs/([^<\s]+?)(?:v\d+)?\s*<", e)
        if not m:
            continue
        out.append(
            FeedEntry(
                arxiv_id=m.group(1),
                title=tag("title"),
                authors=", ".join(
                    _clean(a) for a in re.findall(r"(?s)<author>\s*<name>(.*?)</name>", e)
                ),
                abstract=tag("summary"),
                published=tag("published")[:10],
                categories=tuple(re.findall(r'<category term="([^"]+)"', e)),
                comment=tag("arxiv:comment"),
            )
        )
    return out


def parse_rss(xml: str) -> list[FeedEntry]:
    """The new and cross-listed entries of an rss.arxiv.org Atom feed.

    It has no comment field, and its summary starts "arXiv:<id> Announce Type:
    new Abstract: ...". Replacements are old papers and are left out, as the
    API's submission-date window leaves them out.
    """
    out = []
    for e in re.findall(r"(?s)<entry>(.*?)</entry>", xml):

        def tag(name: str) -> str:
            m = re.search(rf"(?s)<{name}[^>]*>(.*?)</{name}>", e)
            return _clean(m.group(1)) if m else ""

        if tag("arxiv:announce_type") not in ("new", "cross"):
            continue
        m = re.search(r"arxiv\.org/abs/([^\"<\s]+?)(?:v\d+)?[\"<\s]", e)
        if not m:
            continue
        abstract = re.sub(r"(?s)^.*?Abstract:\s*", "", tag("summary"), count=1)
        out.append(
            FeedEntry(
                arxiv_id=m.group(1),
                title=tag("title"),
                authors=tag("dc:creator"),
                abstract=abstract,
                published=tag("published")[:10],
                categories=tuple(re.findall(r'<category term="([^"]+)"', e)),
            )
        )
    return out


def oai_set(category: str) -> str:
    archive = category.split(".")[0]
    return archive if archive in OAI_GROUPS else f"physics:{archive}"


def parse_oai(xml: str) -> tuple[list[FeedEntry], str | None]:
    """The records of one OAI-PMH ListRecords page (arXivRaw), and the token of
    the next page. `published` is the day the record was stamped, which for a
    new paper is the day it was announced."""
    root = ET.fromstring(xml)
    if root.tag != f"{{{_OAI_NS['o']}}}OAI-PMH":  # an error page served as 200
        raise RuntimeError(f"not an OAI-PMH response: <{root.tag}>")
    err = root.find("o:error", _OAI_NS)
    if err is not None:
        if err.get("code") == "noRecordsMatch":  # a day with no announcement
            return [], None
        raise RuntimeError(f"OAI-PMH {err.get('code')}: {(err.text or '').strip()}")
    lr = root.find("o:ListRecords", _OAI_NS)
    out = []
    for rec in lr.findall("o:record", _OAI_NS) if lr is not None else []:
        head = rec.find("o:header", _OAI_NS)
        raw = rec.find("o:metadata/r:arXivRaw", _OAI_NS)
        if head is None or head.get("status") == "deleted" or raw is None:
            continue

        def tag(name: str) -> str:
            return _clean(raw.findtext(f"r:{name}", default="", namespaces=_OAI_NS))

        out.append(FeedEntry(
            arxiv_id=tag("id"),
            title=tag("title"),
            # "A, B and C", as the API lists them: "A, B, C".
            authors=re.sub(r",?\s+and\s+", ", ", tag("authors")),
            abstract=tag("abstract"),
            published=head.findtext("o:datestamp", default="", namespaces=_OAI_NS)[:10],
            categories=tuple(tag("categories").split()),
            comment=tag("comments"),
        ))
    tok = lr.find("o:resumptionToken", _OAI_NS) if lr is not None else None
    return out, ((tok.text or "").strip() or None) if tok is not None else None


def _oai(
    categories: list[str], since: dt.date, until: dt.date, *,
    get: Callable[[str], str], pause: float,
) -> list[FeedEntry]:
    """Every record stamped in [since, until] in the categories' archive groups
    that is a new paper: arXiv numbers a paper when it announces it, so a number
    from before the window's month is an old paper revised or edited since."""
    first = f"{since:%y%m}"
    out: list[FeedEntry] = []
    calls = 0
    for s in dict.fromkeys(oai_set(c) for c in categories):
        params = {"verb": "ListRecords", "metadataPrefix": "arXivRaw", "set": s,
                  "from": since.isoformat(), "until": until.isoformat()}
        while params:
            if calls:
                time.sleep(pause)
            calls += 1
            page, token = parse_oai(get(OAI + "?" + urllib.parse.urlencode(params)))
            out += [e for e in page if re.match(r"\d{4}\.", e.arxiv_id)
                    and e.arxiv_id[:4] >= first]
            params = {"verb": "ListRecords", "resumptionToken": token} if token else {}
    return out


def _window(since: dt.date, until: dt.date) -> str:
    return f"submittedDate:[{since:%Y%m%d}0000 TO {until:%Y%m%d}2359]"


def category_query(categories: Iterable[str], since: dt.date, until: dt.date) -> str:
    cats = " OR ".join(f"cat:{c}" for c in categories)
    return f"({cats}) AND {_window(since, until)}"


def venue_query(
    phrases: Iterable[str], years: Iterable[int], since: dt.date, until: dt.date
) -> str:
    """Papers whose arXiv comment names the venue and one of the years."""
    names = " OR ".join(f'co:"{p}"' for p in phrases)
    yrs = " OR ".join(f"co:{y}" for y in years)
    return f"({names}) AND ({yrs}) AND {_window(since, until)}"


def _query(
    search: str, *, limit: int, get: Callable[[str], str], pause: float
) -> list[FeedEntry]:
    out: list[FeedEntry] = []
    start = 0
    while start < limit:
        n = min(PAGE, limit - start)
        url = API + "?" + urllib.parse.urlencode(
            {
                "search_query": search,
                "sortBy": "submittedDate",
                "sortOrder": "descending",
                "start": start,
                "max_results": n,
            }
        )
        page = parse_feed(get(url))
        out += page
        if len(page) < n:
            break
        start += n
        time.sleep(pause)
    return out


def venues_named(comment: str, venues: dict[str, list[str]]) -> list[str]:
    """The venues whose phrases the comment contains, as whole words."""
    return [
        name
        for name, phrases in venues.items()
        if any(re.search(rf"\b{re.escape(p)}\b", comment, re.IGNORECASE) for p in phrases)
    ]


def harvest(
    *,
    categories: Iterable[str],
    venues: dict[str, list[str]],
    since: dt.date,
    until: dt.date,
    limit: int = 600,
    get: Callable[[str], str] | None = None,
    pause: float = PAUSE,
    log: Callable[[str], None] = lambda m: None,
) -> list[FeedEntry]:
    """Everything announced in [since, until] in the categories or venues
    (through the API, submitted in it), at most `limit` of each, newest first.

    One entry per paper, however many feeds found it; `via` lists them all.
    A feed that fails is logged and skipped: one venue being down is no reason
    to skip the day's reading.
    """
    get = get or (
        lambda url: _get(url, timeout=60.0, retries=RETRIES, backoff=BACKOFF)
    )
    cats = [c for c in categories if c]
    years = sorted({since.year, until.year, until.year + 1})
    phrases = [p for ps in venues.values() for p in ps if p]

    by_id: dict[str, FeedEntry] = {}

    def keep(entries: list[FeedEntry], via: Callable[[FeedEntry], list[str]]) -> None:
        for e in entries:
            cur = by_id.setdefault(e.arxiv_id, e)
            for v in via(e):
                if v not in cur.via:
                    cur.via.append(v)

    if cats:
        try:
            records = _oai(cats, since, until, get=get, pause=pause)
        except Exception as e:
            log(f"  scout: OAI-PMH failed: {type(e).__name__}: {e}; the search API instead")
        else:
            via = "arxiv:" + ",".join(cats)
            wanted = set(cats)
            newest = sorted((e for e in records if wanted & set(e.categories)),
                            key=lambda e: (e.published, e.arxiv_id), reverse=True)
            keep(newest[:limit], lambda e: [via])
            # A venue paper names the venue and a year in its comment, as the
            # API's `co:` query asks.
            named = [e for e in records if any(str(y) in e.comment for y in years)
                     and venues_named(e.comment, venues)]
            keep(named, lambda e: [f"venue:{n}" for n in venues_named(e.comment, venues)])
            n = sum(1 for e in by_id.values() if any(v.startswith("venue:") for v in e.via))
            log(f"  scout: {via} (OAI-PMH): {len(by_id)} paper(s) of "
                f"{len(records)} new in the groups, {n} naming a venue")
            return sorted(by_id.values(), key=lambda e: (e.published, e.arxiv_id),
                          reverse=True)

    if cats:
        via = "arxiv:" + ",".join(cats)
        try:
            entries = _query(category_query(cats, since, until), limit=limit,
                             get=get, pause=pause)
            log(f"  scout: {via}: {len(entries)} paper(s)")
        except Exception as e:
            log(f"  scout: feed {via} failed: {type(e).__name__}: {e}")
            try:
                entries = parse_rss(get(RSS + "+".join(cats)))
                via = "rss:" + ",".join(cats)
                log(f"  scout: {via}: {len(entries)} paper(s) from today's announcement")
            except Exception as e2:
                log(f"  scout: rss fallback failed too: {type(e2).__name__}: {e2}")
                entries = []
        keep(entries, lambda e, via=via: [via])

    if phrases:
        if cats:
            time.sleep(pause)
        try:
            entries = _query(venue_query(dict.fromkeys(phrases), years, since, until),
                             limit=limit, get=get, pause=pause)
            log(f"  scout: venues: {len(entries)} paper(s)")
            keep(entries, lambda e: [f"venue:{n}" for n in venues_named(e.comment, venues)]
                 or ["venue:?"])
        except Exception as e:
            log(f"  scout: feed venues failed: {type(e).__name__}: {e}")
    return sorted(by_id.values(), key=lambda e: (e.published, e.arxiv_id), reverse=True)


# Section headings (as `_detag` writes them) under which papers collect what
# they leave open.
_SECTION = re.compile(
    r"^### [^\n]*?(?:open (?:problems?|questions?)|conclu\w*|discussion|future"
    r"|outlook|further (?:work|directions?|questions?))[^\n]*$",
    re.IGNORECASE | re.MULTILINE,
)


def open_problem_passages(
    text: str, *, window: int = 700, limit: int = 14000, section: int = 7000
) -> str:
    """The parts of a paper where it says what it leaves open.

    First the sections that exist for it -- "Open problems", "Conclusion",
    "Discussion", "Future work", up to `section` characters each -- then a
    window around every other cue phrase, overlapping windows merged, in
    document order, up to `limit` characters in all. This is what the scout
    reads first; the full text stays available to it through `paper_read`.
    """
    spans: list[list[int]] = []
    for m in _SECTION.finditer(text):
        spans.append([m.start(), min(len(text), m.start() + section)])
    for m in _CUE.finditer(text):
        a, b = max(0, m.start() - window), min(len(text), m.end() + window)
        spans.append([a, b])
    spans.sort()
    merged: list[list[int]] = []
    for a, b in spans:
        if merged and a <= merged[-1][1]:
            merged[-1][1] = max(merged[-1][1], b)
        else:
            merged.append([a, b])
    # Section spans go first: when the budget runs out it should be the
    # scattered cue windows that are cut, not the paper's own list.
    in_section = [
        any(a <= m.start() < b for m in _SECTION.finditer(text)) for a, b in merged
    ]
    order = [s for s, sec in zip(merged, in_section) if sec] + [
        s for s, sec in zip(merged, in_section) if not sec
    ]
    out, used = [], 0
    for a, b in order:
        chunk = text[a:b].strip()
        if used + len(chunk) > limit:
            chunk = chunk[: max(0, limit - used)]
        if not chunk:
            break
        out.append(f"[chars {a}-{b}]\n{chunk}")
        used += len(chunk)
        if used >= limit:
            break
    return "\n\n---\n\n".join(out)



# A theorem-like statement as papers set it: a heading ("### Theorem 1.2 .",
# "**Main Theorem**") or a line opening with a numbered one ("Lemma 4 (Name)").
# Only the first ones: the main results come early.
_THEOREM = re.compile(
    r"(?m)^\s*(?:(?:#+|\*\*)\s*(?:Main\s+)?(?:Theorem|Proposition|Corollary|Lemma)\b"
    r"|(?:Main\s+)?(?:Theorem|Proposition|Corollary|Lemma)\s+\d)")


def theorem_passages(text: str, *, window: int = 1500, limit: int = 8000, most: int = 8) -> str:
    """The paper's first theorem-like statements, each with what follows it
    (`window` characters: the statement and the start of its proof), in
    document order, up to `limit` characters. What the scout reads first when
    it records the results a paper proves."""
    out, used, last = [], 0, -1
    for m in list(_THEOREM.finditer(text))[:most]:
        a = m.start()
        if a < last:
            continue
        b = min(len(text), a + window)
        chunk = text[a:b].strip()[: max(0, limit - used)]
        if not chunk:
            break
        out.append(f"[chars {a}-{b}]\n{chunk}")
        used, last = used + len(chunk), b
    return "\n\n".join(out)

def cue_count(text: str) -> int:
    return sum(1 for _ in _CUE.finditer(text))
