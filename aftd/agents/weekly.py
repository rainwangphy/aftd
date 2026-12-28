"""The interpreter's summary reports: what Lean accepted in a week or a month, in words.

    aftd interpret --week                 # the week that contains yesterday
    aftd interpret --week 2026-W40 --write
    aftd interpret --month                # the month that contains yesterday
    aftd interpret --month 2026-10 --write

A monthly report is a weekly report over a calendar month: the same material,
layout, checks and review, over a longer window. Everything below that says
"week" applies to a month alike; `Period` holds what differs.

The per-proof explanation tells a reader how one argument goes. A reader who
comes back once a week needs the other view, and has about ten minutes for it:
which questions were settled, in which fields, from which papers, and what is
still open. A reader who arrives from a shared link has two minutes, and no
field's vocabulary. The report is laid out in layers, so each stops where it
likes:

    the week in one minute   a summary and the three to five highlights, each
                             with one sentence in plain words
    the story of the week    one highlight told for an outsider, with the small
                             instance or table that makes it concrete
    at a glance              every result in one line: field, outcome, source
    by field                 what the week changed in each area, then one short
                             card per result -- in plain words, before, now,
                             why it matters, the idea -- with its Lean links
    still open, terms        the open questions; every abbreviation, defined

The title, the summary, the story and every plain-words line use no
abbreviations at all: they are what gets shared. A Chinese version of the short
layers (`zh`) is translated from the checked English and checked again: the
same numbers, the same arXiv numbers, no names.

It is written by the interpreter's model and kept to the interpreter's
standard:

*Built from what Lean accepted.* The material is assembled by code, not
recalled by the model: every theorem whose first `node_proved` event falls in
the week (and whose axioms are trusted), the announcements published that
week, the statements posed and the open problems listed that week. The
numbers printed with the report, its length and reading time are computed
here, never written by the model.

*Checked before it is kept.* The terminal tool,
`submit_weekly_report`, refuses a report that names a declaration Lean did not
accept this week, cites an arXiv number that is not in the material, leaves a
published announcement uncovered, names an author of a paper it cites, uses an
abbreviation its glossary does not define, or runs past the word limits that
keep it a ten-minute read. A report that passes is then read by a second
model call against the material -- the outcome label, the direction of each
claim, its numbers -- and each problem it can back with an exact quote from
the material goes back too. A refused report goes back with every reason at
once, at most `weekly_max_rounds` times; one still failing is kept with its
issues listed, and `--write` will not publish it.

Reports live in `platform/web/weekly/<week>.json` and
`platform/web/monthly/<month>.json`; the site builds a page for each and the
News section links to it. `aftd daily --phase weekly`, run after Sunday's
daily is published and explained, writes the report on the week that Sunday
ends, and after the last day of a month, the month's.
"""

from __future__ import annotations

import datetime as dt
import json
import math
import re
from dataclasses import asdict, dataclass, field, replace
from pathlib import Path
from typing import Any

from ..config import TRUSTED_AXIOMS, Config
from ..kb import Node, Store
from ..kb.research import TIER_RANK
from .base import Agent, Tool, ToolOutcome
from .interpreter import Interpretation, interpreter_spec
from .prompts import WEEKLY_REVIEW_SYSTEM, WEEKLY_SYSTEM, WEEKLY_ZH_SYSTEM

NEWS_PATH = Path("platform") / "web" / "news.json"
WEEKLY_DIR = Path("platform") / "web" / "weekly"
MONTHLY_DIR = Path("platform") / "web" / "monthly"


@dataclass(frozen=True)
class Period:
    """What a week and a month differ in: the words, and where the report goes."""

    kind: str  # week | month
    noun: str  # "week", "month"
    adjective: str  # "weekly", "monthly"
    directory: Path  # where the site reads the reports
    news_key: str  # the News entry's key for the label: "week", "month"
    max_results: int
    max_words: int  # the prose; the glossary is for looking up, not reading through
    cover_all: bool  # every announcement of the period gets a result


# A ten-minute read: about 200 words a minute for technical prose.
WORDS_PER_MINUTE = 200
# The month is short (user, 2026-10-31: "月报不用写那么长"): its weeks' reports
# hold the rest. A full-length month also never got written: the 2026-10
# writer spent every turn's 32k output tokens thinking over 300k of material.
PERIODS = {
    "week": Period("week", "week", "weekly", WEEKLY_DIR, "week", 24, 2800, True),
    "month": Period("month", "month", "monthly", MONTHLY_DIR, "month", 8, 900, False),
}
FORMAT = 3  # the report layout below; the site reads 2 and 3

MAX_PER_GROUP = 40  # theorems listed per source in the prompt

MAX_HIGHLIGHTS = 5
MAX_OUTLOOK = 5
# Words per field of the report. A card that runs past these is a paragraph
# again, and the reader is back to digging the result out of it.
LIMITS = {
    "title": 16,
    "summary": 90,
    "context": 50,
    "headline": 16,
    "plain": 30,
    "before": 35,
    "answer": 45,
    "why": 30,
    "idea": 30,
    "outlook": 30,
    "meaning": 40,
    "lead_title": 14,
    "story": 220,
    "caption": 30,
    "cell": 6,
}
MAX_TABLE = 8  # rows, and columns, of the story's example
# The Chinese version is measured in characters (a Latin word counts as its letters).
ZH_LIMITS = {"title": 40, "summary": 220, "lead_title": 30, "story": 750, "caption": 80,
             "headline": 50, "plain": 80, "outlook": 80, "meaning": 100, "cell": 24}
ZH_OUTCOMES = {"proved": "证明", "disproved": "否定", "partial": "部分结果",
               "new": "新结果", "formalized": "形式化验证"}
OUTCOMES = {
    "proved": "Proved",  # a conjecture or open question answered in the affirmative
    "disproved": "Disproved",  # a counterexample: a conjecture or a published claim is false
    "partial": "Partial",  # a special case, a bound, a step towards the question
    "new": "New result",  # a statement this knowledge base posed itself
    "formalized": "Formalized",  # a published result, now checked in Lean: the paper's
}
# What the main theorem's provenance (aftd/kb/provenance.py) allows a result
# to be called. A formalization is the paper's result, however hard the Lean
# was; an erratum is a published claim shown false.
OUTCOME_OF = {
    "literature": {"formalized"},
    "erratum": {"disproved"},
    "original": {"proved", "disproved", "partial", "new"},
}
# How the corpus abbreviates what the prose spells out.
_SPELL = [(r"\bthm\.?(?=\s*\d)", "theorem"), (r"\bconj\.?(?=\s*\d)", "conjecture"),
          (r"\bprop\.?(?=\s*\d)", "proposition"), (r"\bsec\.?(?=\s*\d)", "section"),
          (r"\bdef\.?(?=\s*[a-z]?\d)", "definition"), (r"\blem\.?(?=\s*\d)", "lemma"),
          (r"\bcor\.?(?=\s*\d)", "corollary"), (r"\bapp\.?(?=\s*[a-z]?\d)", "appendix"),
          (r"§\s*", "section ")]
# Standard abbreviations, defined once here rather than by the model each week:
# a definition the model writes from memory can be wrong in a way no check
# here would see. These override the model's, and are added wherever the
# prose uses them. Terms of one paper are left to the model, from the material.
TERMS = {
    "EF": "Envy-free: no agent prefers another agent's bundle to its own.",
    "EF1": "Envy-free up to one item: any envy disappears once some single item is "
    "removed (a good from the envied bundle, or a chore from the envious agent's own).",
    "EFX": "Envy-free up to any item: envy disappears whichever single item is removed "
    "(any good from the envied bundle, or any chore from the envious agent's own).",
    "EEF1": "Epistemic EF1: for each agent, the items it does not hold can be "
    "redistributed among the others so that the agent is EF1 towards all of them.",
    "PROP": "Proportional: every agent gets at least a 1/n share of its value for all items.",
    "PROP1": "Proportional up to one item: proportionality holds once a single item is "
    "added to the agent's bundle (goods) or removed from it (chores).",
    "PROPX": "Proportional up to any item: for chores, removing any single chore from "
    "an agent's bundle brings its cost down to its proportional share.",
    "PROPm": "Proportional up to the maximin item: an agent's bundle, plus the largest "
    "of the least valuable items in the other agents' bundles, reaches its proportional share.",
    "MMS": "Maximin share: the best value an agent can guarantee by splitting all items "
    "into n bundles and receiving the worst one.",
    "PMMS": "Pairwise maximin share: for every two agents, re-splitting their combined "
    "items into two bundles could not give either one a better worst bundle.",
    "APS": "AnyPrice share: the value an agent can secure against every price vector "
    "summing to 1, buying any bundle within its entitlement.",
    "MXS": "Minimum EFX share: the least value an agent receives in any allocation in "
    "which it is EFX towards every other agent.",
    "MNW": "Maximum Nash welfare: an allocation maximising the product of the agents' values.",
    "PO": "Pareto optimal: no other outcome is better for someone and worse for no one.",
    "JR": "Justified representation: every group of at least n/k voters approving a "
    "common candidate has a member who approves some committee member. Droop versions "
    "use n/(k + 1) in place of n/k.",
    "PJR": "Proportional justified representation: a group of ℓ·n/k voters who agree on "
    "ℓ candidates approves, between its members, at least ℓ committee members.",
    "EJR": "Extended justified representation: in a group of ℓ·n/k voters who agree on "
    "ℓ candidates, some single member approves at least ℓ committee members.",
    "FJR": "Fully justified representation: a strengthening of EJR to groups that only "
    "partly agree, each member approving enough of a common set of candidates.",
    "PJR+": "PJR+: like PJR, but triggered by any unelected candidate the whole group "
    "approves, which makes it checkable in polynomial time.",
    "EJR+": "EJR+: like EJR, but triggered by any unelected candidate the whole group "
    "approves, which makes it checkable in polynomial time.",
    "NE": "Nash equilibrium: no player gains by changing its strategy alone.",
    "PNE": "Pure Nash equilibrium: a Nash equilibrium in which no player randomises.",
    "OPT": "The optimum: the best value achievable, used as the benchmark.",
    "CNF": "Conjunctive normal form: a Boolean formula written as an AND of ORs.",
    "SAT": "Boolean satisfiability: whether some assignment makes a formula true.",
}
# Capitalised words that are not abbreviations a reader needs spelled out.
KNOWN_CAPS = frozenset(
    "AAAI EC STOC FOCS SODA WINE IJCAI ICALP ICML ACM SIAM NP II III IV AI".split()
)

# Claims of importance or priority the material cannot back: the outcome and
# the "why" say what changed; adjectives do not.
_HYPE = re.compile(r"\b(major|breakthrough|landmark|remarkable|groundbreaking|striking|"
                   r"first[- ]ever|for the first time|the first (?:mechanism|result|proof|"
                   r"algorithm|construction|example))\b", re.I)
_WEEK = re.compile(r"^(\d{4})-W(\d{2})$")
_MONTH = re.compile(r"^(\d{4})-(\d{2})$")
_TICKED = re.compile(r"`([^`\n]+)`")
_ARXIV = re.compile(r"(?<![\d.])(\d{4}\.\d{4,5})(?:v\d+)?(?![\d])")
# An abbreviation: two or more capitals, digits or `+`, standing alone
# (EF1, PROP1, MXS, PJR+, and the JR of Droop-JR).
_ABBR = re.compile(r"(?<![A-Za-z0-9])([A-Z][A-Z0-9+]*[A-Z0-9+]|PROPm)(?![A-Za-z0-9])")
# What the model must not invent: a numbered reference into a paper, and a
# number that is not a small integer. Each must occur in the material.
_REF = re.compile(r"\b(?:Theorem|Conjecture|Lemma|Proposition|Corollary|Remark|"
                  r"Section|Question|Problem|Open problem|Example|Definition|Appendix)"
                  r"\s+[A-Z]?\d+(?:\.\d+)*", re.I)
# Counts spelled out ("twenty-one questions") are numbers too.
_NUMWORD = re.compile(r"\b(?:eleven|twelve|(?:thir|four|fif|six|seven|eigh|nine)teen|"
                      r"(?:twenty|thirty|forty|fifty|sixty|seventy|eighty|ninety)"
                      r"(?:[- ](?:one|two|three|four|five|six|seven|eight|nine))?|"
                      r"hundred|dozens?)\b", re.I)
_NUM = re.compile(r"(?<![\w.])\d+(?:[./]\d+)+(?![\w])|(?<![\w.])\d{2,}(?![\w.])")


def _words(text: str) -> int:
    return len((text or "").split())


def abbreviations(text: str) -> set[str]:
    return {a for a in _ABBR.findall(text or "") if sum(c.isupper() for c in a) >= 2}


# ------------------------------------------------------------------ weeks
def week_label(monday: dt.date) -> str:
    y, w, _ = monday.isocalendar()
    return f"{y}-W{w:02d}"


def parse_week(spec: str | None, today: dt.date | None = None) -> dt.date:
    """The Monday of a week: `2026-W40`, any date in it, or -- by default --
    the week that contains yesterday, so a Monday run reports the week just
    ended."""
    today = today or dt.date.today()
    if not spec:
        d = today - dt.timedelta(days=1)
    elif m := _WEEK.match(spec):
        d = dt.date.fromisocalendar(int(m[1]), int(m[2]), 1)
    else:
        try:
            d = dt.date.fromisoformat(spec)
        except ValueError:
            raise ValueError(f"not a week: {spec!r} (use 2026-W40 or a date)") from None
    return d - dt.timedelta(days=d.weekday())


def month_label(first: dt.date) -> str:
    return f"{first:%Y-%m}"


def month_end(first: dt.date) -> dt.date:
    nxt = (first.replace(day=28) + dt.timedelta(days=4)).replace(day=1)
    return nxt - dt.timedelta(days=1)


def parse_month(spec: str | None, today: dt.date | None = None) -> dt.date:
    """The first day of a month: `2026-10`, any date in it, or -- by default --
    the month that contains yesterday, so a run on the 1st reports the month
    just ended."""
    today = today or dt.date.today()
    if not spec:
        d = today - dt.timedelta(days=1)
    elif m := _MONTH.match(spec):
        try:
            d = dt.date(int(m[1]), int(m[2]), 1)
        except ValueError:
            raise ValueError(f"not a month: {spec!r} (use 2026-10 or a date)") from None
    else:
        try:
            d = dt.date.fromisoformat(spec)
        except ValueError:
            raise ValueError(f"not a month: {spec!r} (use 2026-10 or a date)") from None
    return d.replace(day=1)


def _span(start: dt.date, end: dt.date) -> str:
    if start.day == 1 and end == month_end(start):
        return f"{start:%B %Y}"
    if start.month == end.month:
        return f"{start.day}–{end.day} {end:%b %Y}"
    return f"{start.day} {start:%b} – {end.day} {end:%b %Y}"


def _clip(text: str, n: int) -> str:
    text = " ".join((text or "").split())
    return text if len(text) <= n else text[: n - 1].rsplit(" ", 1)[0] + "…"


def _n(k: int, word: str, plural: str = "") -> str:
    return f"{k} {word if k == 1 else plural or word + 's'}"


def _arxiv(text: str) -> set[str]:
    return set(_ARXIV.findall(text or ""))


def _announcement_ids(a: dict) -> set[str]:
    """The arXiv ids an announcement names, in its body or its links."""
    return _arxiv(a.get("body", "")) | _arxiv(json.dumps(a.get("links") or []))


_KB_WORDS = re.compile(r"\b(k)nowledge[\s-]+(base)", re.I)


def site_words(obj: Any) -> Any:
    """`obj` with "knowledge base" written as the site's word, "knowledgebase".

    The site's CI rejects the two-word name on any public page, and the agents'
    prose uses it freely: the publish of 2026-10-31 stopped on a blog post's
    "the knowledge base had refutations"."""
    if isinstance(obj, str):
        return _KB_WORDS.sub(lambda m: m.group(1) + "nowledge" + m.group(2).lower(), obj)
    if isinstance(obj, list):
        return [site_words(x) for x in obj]
    if isinstance(obj, dict):
        return {k: site_words(v) for k, v in obj.items()}
    return obj


def _clean(n: Node) -> bool:
    axioms = [a.strip() for a in (n.axioms or "").split(",") if a.strip()]
    return all(a in TRUSTED_AXIOMS for a in axioms)


# --------------------------------------------------------------- material
@dataclass
class Theorem:
    name: str
    topic: str
    informal: str
    source: str = ""  # "arXiv:2609.10493", or "" when it has none
    sketch: str = ""  # the interpreter's proof sketch, when current
    provenance: str = ""  # literature | original | erratum | lemma, or "" if unlabelled
    cite: str = ""  # meta["source"] as written: "arXiv:2410.15738 Thm 7"
    research: str = ""  # why it is a research-level result (kb/research.py), or ""
    tier: str = ""  # its tier: low | medium | top, or ""
    post: str = ""  # its blog post's slug, or "": a post is one research-level result


@dataclass
class Material:
    """Everything the report may draw on, assembled by code."""

    week: str  # the period's label: 2026-W40, or 2026-10 for a month
    start: dt.date  # Monday, or the 1st
    end: dt.date  # Sunday, or the last day of the month
    partial: bool  # the period is not over yet
    period: str = "week"  # week | month
    theorems: list[Theorem] = field(default_factory=list)
    announcements: list[dict] = field(default_factory=list)  # News, kind proof
    context: list[dict] = field(default_factory=list)  # News, other kinds
    open: list[str] = field(default_factory=list)  # English of unproved statements
    papers: list[tuple[str, str]] = field(default_factory=list)  # read this week
    titles: dict[str, str] = field(default_factory=dict)  # arXiv id -> title
    topic_titles: dict[str, str] = field(default_factory=dict)
    authors: set[str] = field(default_factory=set)  # full names, never to be printed
    new_problems: list[tuple[str, str]] = field(default_factory=list)  # (title, source)

    @property
    def noun(self) -> str:
        return PERIODS[self.period].noun

    def names(self) -> set[str]:
        return {t.name for t in self.theorems}

    def corpus(self) -> str:
        """Everything the model was shown, as one text: what a reference or a
        number in the report has to be found in."""
        if not getattr(self, "_corpus", ""):
            self._corpus = render_material(self, "English") + "\n" + "\n".join(
                self.titles.values())
        return self._corpus

    def sources_of(self) -> dict[str, str]:
        return {t.name: t.source for t in self.theorems}

    def provenance_of(self) -> dict[str, str]:
        return {t.name: t.provenance for t in self.theorems}

    def field_of(self, t: Theorem) -> str:
        return self.topic_titles.get(t.topic) or t.topic

    def fields(self) -> list[str]:
        """The fields a report is organised by: the curriculum topics of the
        week's theorems, by their titles."""
        return sorted({self.field_of(t) for t in self.theorems})

    def arxiv_ids(self) -> set[str]:
        """Every arXiv id the writer was given: the fields below, and whatever
        else the material names (a list entry's "Compare arXiv:..." kept
        18 of W52's ids out, and the report was refused for citing one)."""
        ids = set(self.titles) | _arxiv(render_material(self, "en"))
        for t in self.theorems:
            ids |= _arxiv(t.source) | _arxiv(t.informal)
        for a in self.announcements + self.context:
            ids |= _announcement_ids(a)
        for _, src in self.new_problems:
            ids |= _arxiv(src)
        return ids | {a for a, _ in self.papers}

    def stats(self) -> dict[str, int]:
        prov = [t.provenance for t in self.theorems]
        return {
            **{k: prov.count(k) for k in ("original", "erratum", "literature", "lemma")},
            "theorems": len(self.theorems),
            # One per blog post, as the News and the status page count them.
            "research": len({t.post or t.name for t in self.theorems if t.research}),
            "research_theorems": sum(1 for t in self.theorems if t.research),
            "sources": len({t.source for t in self.theorems if t.source}),
            "topics": len({t.topic for t in self.theorems}),
            "announcements": len(self.announcements),
            "open": len(self.open),
            "papers_read": len(self.papers),
        }

    def groups(self) -> list[tuple[str, list[Theorem]]]:
        """Theorems by source paper, then by topic for the rest; largest first."""
        by: dict[str, list[Theorem]] = {}
        for t in self.theorems:
            if t.source:
                title = self.titles.get(t.source.removeprefix("arXiv:"), "")
                key = f"{t.source}" + (f" — {title}" if title else "")
            else:
                key = f"Topic: {self.topic_titles.get(t.topic) or t.topic}"
            by.setdefault(key, []).append(t)
        return sorted(by.items(), key=lambda kv: (-len(kv[1]), kv[0]))


def _source_of(n: Node, problems) -> str:
    src = str(n.meta.get("source") or "")
    if not src and n.meta.get("open_problem_id") and problems is not None:
        p = problems.get(n.meta["open_problem_id"])
        src = p.source if p else ""
    m = _ARXIV.search(src)
    return f"arXiv:{m[1]}" if m else ""


def gather(
    store: Store,
    news: list[dict],
    monday: dt.date,
    *,
    now: dt.datetime | None = None,
    period: str = "week",
) -> Material:
    """The material of the week that starts on `monday` -- or, with
    `period="month"`, of the month that starts on that day (the 1st)."""
    from ..kb import OpenProblems
    from ..kb.research import announced, problem_links, tier_of

    now = now or dt.datetime.now()
    if period == "month":
        sunday = month_end(monday)
        label = month_label(monday)
    else:
        sunday = monday + dt.timedelta(days=6)
        label = week_label(monday)
    t0 = dt.datetime.combine(monday, dt.time()).timestamp()
    t1 = dt.datetime.combine(sunday + dt.timedelta(days=1), dt.time()).timestamp()
    m = Material(
        week=label, start=monday, end=sunday,
        partial=now.timestamp() < t1, period=period,
    )
    problems = OpenProblems(store)
    m.topic_titles = {
        r["name"]: r["title"] for r in store.conn.execute("SELECT name, title FROM topics")
    }

    # When each theorem was *first* proved: a rename or a re-verification
    # later on is not news. A node inserted already proved may have no event;
    # it was proved when it was made.
    first = {
        nid: ts
        for nid, ts in store.conn.execute(
            "SELECT node_id, MIN(ts) FROM events WHERE kind='node_proved' "
            "AND node_id IS NOT NULL GROUP BY node_id"
        )
    }
    # Declarations imported from a Lean library are proved, but not the week's
    # work: one import would bury the week's results under thousands.
    week_nodes: list[Node] = []
    for n in store.nodes(status="proved"):
        if n.kind != "theorem" or not _clean(n) or n.meta.get("lean_from"):
            continue
        if t0 <= first.get(n.id, n.created_at) < t1:
            week_nodes.append(n)

    # Announcements dated in the week; their declarations count as the week's
    # even when one was proved a little earlier, since that is what was announced.
    in_week = lambda e: monday.isoformat() <= e.get("date", "") <= sunday.isoformat()
    m.announcements = [e for e in news if e.get("kind") == "proof" and in_week(e)]
    m.context = [e for e in news if e.get("kind") in ("daily", "launch") and in_week(e)]
    have = {n.name for n in week_nodes}
    for a in m.announcements:
        for name in a.get("declarations") or []:
            n = store.by_name(name)
            if n and name not in have and n.status == "proved" and n.kind == "theorem" and _clean(n):
                week_nodes.append(n)
                have.add(name)

    links = problem_links(problems)
    for n in sorted(week_nodes, key=lambda n: (n.proved_seq, n.name)):
        it = Interpretation.of(n)
        m.theorems.append(Theorem(
            name=n.name, topic=n.topic, informal=n.informal,
            source=_source_of(n, problems),
            sketch=it.summary if it is not None and it.ok else "",
            provenance=str(n.meta.get("provenance") or ""),
            cite=" ".join(str(n.meta.get("source") or "").split()),
            research=announced(n, links),
            tier=tier_of(n) if announced(n, links) else "",
            post=str(n.meta.get("blog") or ""),
        ))

    m.open = [
        n.informal for n in store.nodes()
        if n.kind == "theorem" and t0 <= n.created_at < t1
        and n.status not in ("proved", "rejected", "split") and n.informal.strip()
    ]

    m.new_problems = [(p.title, p.source) for p in problems.all() if t0 <= p.found_at < t1]

    rows = store.conn.execute(
        "SELECT arxiv_id, title, authors, verdict, scanned_at FROM scouted_papers"
    ).fetchall()
    wanted = {t.source.removeprefix("arXiv:") for t in m.theorems if t.source}
    for a in m.announcements:
        wanted |= _announcement_ids(a)
    for r in rows:
        aid = r["arxiv_id"]
        read = str(r["verdict"]).startswith("read") and t0 <= r["scanned_at"] < t1
        if read:
            m.papers.append((aid, r["title"]))
        if read or aid in wanted:
            m.titles[aid] = " ".join(str(r["title"]).split())
            m.authors |= {
                " ".join(a.split()) for a in str(r["authors"]).split(",")
                if " " in a.strip()
            }
    for t in m.theorems:  # titles the open-problem list knows and the feeds did not
        aid = t.source.removeprefix("arXiv:")
        if aid and aid not in m.titles:
            for p in problems.all(source=t.source):
                if p.source_title:
                    m.titles[aid] = p.source_title
                    break
    return m


def render_material(m: Material, language: str) -> str:
    st = m.stats()
    p, w = PERIODS[m.period], m.noun
    parts = [
        f"Write the {p.adjective} report for {m.week} ({_span(m.start, m.end)}). "
        f"Write in {language}.",
    ]
    if m.period != "week":
        parts.append(f"This is a {p.adjective} report: wherever your instructions say "
                     f"week, read {w}. Keep it short: at most {p.max_results} results, "
                     f"the {w}'s most important (research-level ones first), and at most "
                     f"{p.max_words} words. The weekly reports already list the rest, so "
                     f"leave the minor results out rather than merging them in, and not "
                     f"every announcement needs a result of its own.")
    n_posts = len({t.post or t.name for t in m.theorems if t.research})
    if p.cover_all and n_posts > p.max_results:
        parts.append(f"This {w} has {n_posts} research-level results, more than the "
                     f"{p.max_results} results a report may have: give the {p.max_results} "
                     f"most important (highest tier first) a result each and leave the rest "
                     f"out; the blog already has every one.")
    parts += [
        "",
        f"### The {w}'s numbers (computed; printed with the report)",
        f"- theorems Lean accepted: {st['theorems']}",
        f"- research-level results among them: {st['research']} (one per blog post; "
        f"{st['research_theorems']} theorem(s))",
        f"- papers they come from: {st['sources']}; topics: {st['topics']}",
        f"- announcements published: {st['announcements']}",
        f"- statements posed this {w} and still unproved: {st['open']}",
        f"- new papers read: {st['papers_read']}",
        f"- by provenance: {st['original']} original, {st['erratum']} errata, "
        f"{st['literature']} formalizations of published results, {st['lemma']} helper lemmas",
    ]
    if m.partial:
        parts.append(f"- the {w} is not over: this is the report so far")
    # Heaviest first: the lead goes to the highest tier.
    # One per blog post: a post may hold several theorems (same-conjecture
    # posts were merged 12 December), and one of them is the result's `main`,
    # the rest its declarations.
    posts: dict[str, list[Theorem]] = {}
    for t in m.theorems:
        if t.research:
            posts.setdefault(t.post or t.name, []).append(t)
    research = sorted(posts.values(), key=lambda ts: -max(TIER_RANK.get(t.tier, -1) for t in ts))
    parts += ["", f"### Research-level results this {w} (one per line, each a result of its "
                  "own with one of the line's theorems as `main` and the others among its "
                  "declarations; the tier says how much it weighs -- say no more than it does)"]
    parts += [f"- {', '.join(t.name for t in ts)} ({ts[0].tier or 'untiered'} tier): "
              f"{_clip(ts[0].research, 240)}" for ts in research] or ["(none)"]
    parts += ["", "### Fields (use exactly these names for `fields[].name`)"]
    parts += [f"- {f}" for f in m.fields()]
    parts += ["", f"### Announcements published this {w}"
              + (" (cover every one)" if p.cover_all else "")]
    if not m.announcements:
        parts.append("(none)")
    for i, a in enumerate(m.announcements, 1):
        parts += [
            "",
            f"#### A{i}. {a.get('title', '')} ({a.get('date', '')})",
            a.get("body", "").strip(),
            "Declarations: " + ", ".join(a.get("declarations") or []),
        ]
    if m.context:
        parts += ["", f"### Other notes from this {w}'s News (context only)"]
        parts += [f"- {e.get('date')}: {e.get('title')}" for e in m.context]
    parts += ["", f"### Every theorem Lean accepted this {w}, by source"]
    for key, ts in m.groups():
        fields = sorted({m.field_of(t) for t in ts})
        parts += ["", f"#### {key} ({len(ts)} theorem(s); field: {', '.join(fields)})"]
        # Results first: a helper lemma is never what a reader came for.
        ts = sorted(ts, key=lambda t: (not t.research, t.provenance == "lemma"))
        for t in ts[:MAX_PER_GROUP]:
            label = t.provenance or "unlabelled"
            if t.cite and t.provenance != "lemma":
                label += f"; source: {_clip(t.cite, 160)}"
            if t.research:
                label += f"; research-level, {t.tier or 'untiered'} tier"
            line = f"- {t.name} [{label}]: {_clip(t.informal, 240) or '(no English)'}"
            if t.sketch:
                line += f"\n  Proof idea: {_clip(t.sketch, 280)}"
            parts.append(line)
        if len(ts) > MAX_PER_GROUP:
            parts.append(f"- … and {len(ts) - MAX_PER_GROUP} more of the same kind")
    parts += ["", f"### Statements posed this {w} that Lean has NOT accepted (open)"]
    parts += [f"- {_clip(x, 200)}" for x in m.open[:30]] or ["(none)"]
    if len(m.open) > 30:
        parts.append(f"- … and {len(m.open) - 30} more")
    if m.new_problems:
        parts += ["", f"### Open problems newly listed from this {w}'s reading"]
        parts += [f"- {_clip(t, 160)}" + (f" ({s})" if s else "") for t, s in m.new_problems[:20]]
    return "\n".join(parts)


# ----------------------------------------------------------------- report
_STR = {"type": "string"}


_RESULT = {
    "type": "object",
    "properties": {
        "headline": {**_STR, "description": "the result as a news headline, answer "
                     f"first; at most {LIMITS['headline']} words"},
        "outcome": {"type": "string", "enum": list(OUTCOMES),
                    "description": "follows the main theorem's provenance. original: "
                    "proved (a conjecture or open question answered yes), disproved (a "
                    "counterexample to a conjecture), partial (a special case, a bound, a "
                    "step) or new (a statement posed here); erratum: disproved; "
                    "literature: formalized"},
        "plain": {**_STR, "description": "the result in one sentence for a reader with "
                  "no background in the field: everyday words, no abbreviations, no "
                  f"symbols; at most {LIMITS['plain']} words"},
        "before": {**_STR, "description": "where things stood before, as a statement: "
                   "what was open, conjectured or claimed, for a reader outside the "
                   f"field; at most {LIMITS['before']} words"},
        "answer": {**_STR, "description": "what is now known, concretely: the "
                   "statement, the numbers; for a formalization, what the paper proved "
                   f"and what is now checked; at most {LIMITS['answer']} words"},
        "why": {**_STR, "description": "what this changes: the gap it closes, the "
                f"claim it corrects; at most {LIMITS['why']} words"},
        "idea": {**_STR, "description": "the idea of the proof or the counterexample "
                 f"in one or two sentences, or empty; at most {LIMITS['idea']} words"},
        "source": {**_STR, "description": "arXiv:NNNN.NNNNN of the paper the question "
                   "comes from, or empty"},
        "main": {**_STR, "description": "the one theorem that states the result"},
        "declarations": {"type": "array", "items": _STR,
                         "description": "every theorem of this week's list the result "
                         "rests on, the main one included"},
        "highlight": {"type": "boolean", "description": f"one of the week's "
                      f"{MAX_HIGHLIGHTS} most important results"},
    },
    "required": ["headline", "plain", "outcome", "before", "answer", "why", "main",
                 "declarations", "highlight"],
}
_SCHEMA = {
    "type": "object",
    "properties": {
        "title": {**_STR, "description": "the week's main results in one line; at most "
                  f"{LIMITS['title']} words"},
        "summary": {**_STR, "description": "the week in one minute: what was settled, "
                    f"in plain words, no abbreviations; at most {LIMITS['summary']} words"},
        "lead": {
            "type": "object",
            "description": "the story of the week: one highlighted result told for a "
                           "reader outside the field",
            "properties": {
                "main": {**_STR, "description": "the main theorem of the highlighted "
                         "result the story tells"},
                "title": {**_STR, "description": "the story's headline, in everyday "
                          f"words; at most {LIMITS['lead_title']} words"},
                "story": {**_STR, "description": "two to four short paragraphs, "
                          "separated by a blank line: the situation, the question, what "
                          "is now known and how it can be seen; no abbreviations; at "
                          f"most {LIMITS['story']} words"},
                "example": {
                    "type": "object",
                    "description": "optional: the small instance or table of values the "
                                   "material states, which makes the result concrete; "
                                   "omit it when the material gives none",
                    "properties": {
                        "caption": {**_STR, "description": "what the table shows; at "
                                    f"most {LIMITS['caption']} words"},
                        "header": {"type": "array", "items": _STR},
                        "rows": {"type": "array", "items": {"type": "array", "items": _STR},
                                 "description": f"at most {MAX_TABLE} rows of at most "
                                 f"{MAX_TABLE} cells, each at most {LIMITS['cell']} words"},
                    },
                    "required": ["caption", "header", "rows"],
                },
            },
            "required": ["main", "title", "story"],
        },
        "fields": {
            "type": "array",
            "description": "the week by field, most significant first",
            "items": {
                "type": "object",
                "properties": {
                    "name": {**_STR, "description": "one of the field names listed"},
                    "context": {**_STR, "description": "what the week changed in this "
                                f"area, as a whole; at most {LIMITS['context']} words"},
                    "results": {"type": "array", "items": _RESULT},
                },
                "required": ["name", "context", "results"],
            },
        },
        "outlook": {"type": "array", "items": _STR,
                    "description": f"up to {MAX_OUTLOOK} open questions worth watching, "
                    f"one sentence each; at most {LIMITS['outlook']} words each"},
        "glossary": {
            "type": "array",
            "description": "every abbreviation used anywhere in the report, defined",
            "items": {
                "type": "object",
                "properties": {
                    "term": _STR,
                    "meaning": {**_STR, "description": "what it stands for and means; "
                                f"at most {LIMITS['meaning']} words"},
                },
                "required": ["term", "meaning"],
            },
        },
    },
    "required": ["title", "summary", "lead", "fields", "outlook", "glossary"],
}
PROSE = ("headline", "plain", "before", "answer", "why", "idea")


@dataclass
class WeeklyReport:
    week: str  # the period's label: 2026-W40, or 2026-10 for a month
    start: str
    end: str
    format: int = FORMAT
    period: str = "week"  # week | month
    partial: bool = False
    language: str = "English"
    model: str = ""
    generated: str = ""
    title: str = ""
    summary: str = ""
    # {main, title, story, example?}; example is {caption, header, rows}
    lead: dict[str, Any] = field(default_factory=dict)
    fields: list[dict[str, Any]] = field(default_factory=list)
    outlook: list[str] = field(default_factory=list)
    glossary: list[dict[str, str]] = field(default_factory=list)
    stats: dict[str, int] = field(default_factory=dict)
    issues: list[str] = field(default_factory=list)
    rounds: int = 0
    # The Chinese version, or {} when there is none: {title, summary, lead,
    # results: [{headline, plain}] in the report's order, outlook, glossary}.
    # A translation that fails its checks is left out and its reasons kept
    # here; the English report is published either way.
    zh: dict[str, Any] = field(default_factory=dict)
    zh_issues: list[str] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return bool(self.title) and bool(self.results()) and not self.issues

    def to_json(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_json(cls, d: dict[str, Any]) -> "WeeklyReport":
        return cls(**{k: v for k, v in d.items() if k in cls.__dataclass_fields__})

    def results(self) -> list[dict[str, Any]]:
        return [r for f in self.fields for r in f["results"]]

    def declarations(self) -> list[str]:
        return list(dict.fromkeys(x for r in self.results() for x in r["declarations"]))

    def lead_text(self) -> list[str]:
        """The story of the week, its example included."""
        ld = self.lead or {}
        ex = ld.get("example") or {}
        out = [ld.get("title", ""), ld.get("story", ""), ex.get("caption", "")]
        out += [" ".join(ex.get("header") or [])]
        out += [" ".join(row) for row in ex.get("rows") or []]
        return [x for x in out if x]

    def prose(self) -> list[str]:
        """Every piece of text a reader reads, the glossary aside."""
        out = [self.title, self.summary, *self.lead_text(), *self.outlook]
        for f in self.fields:
            out += [f["name"], f["context"]] + [r.get(k, "") for r in f["results"]
                                                for k in PROSE]
        return [x for x in out if x]

    def short(self) -> list[str]:
        """The short version: the minute, the highlights in plain words, the story."""
        ld = self.lead or {}
        return [x for x in [self.title, self.summary, ld.get("title", ""),
                            ld.get("story", ""),
                            *(r.get("plain", "") for r in self.results() if r["highlight"])]
                if x]

    def words(self) -> int:
        return sum(_words(x) for x in self.prose())

    def minutes(self) -> int:
        return max(1, math.ceil(self.words() / WORDS_PER_MINUTE))

    def short_minutes(self) -> int:
        return max(1, math.ceil(sum(_words(x) for x in self.short()) / WORDS_PER_MINUTE))

    def span(self) -> str:
        return _span(dt.date.fromisoformat(self.start), dt.date.fromisoformat(self.end))

    @property
    def kind(self) -> Period:
        return PERIODS[self.period]

    def numbers(self) -> str:
        s = self.stats
        out = (
            f"Lean accepted {_n(s.get('theorems', 0), 'new theorem')} this {self.kind.noun}"
            + (" so far" if self.partial else "")
            + f", drawn from {_n(s.get('sources', 0), 'paper')} and "
            f"{_n(s.get('topics', 0), 'topic')}."
        )
        if any(s.get(k) for k in ("original", "erratum", "literature", "lemma")):
            out += (f" Of these, {_n(s.get('original', 0), 'is new here', 'are new here')}, "
                    f"{_n(s.get('erratum', 0), 'corrects', 'correct')} a published claim, "
                    f"{_n(s.get('literature', 0), 'formalizes', 'formalize')} a published "
                    f"result and {_n(s.get('lemma', 0), 'is a helper lemma', 'are helper lemmas')}.")
        if "research" in s:
            # Counted in blog posts, as the News and the status page count them.
            r, rt = s["research"], s.get("research_theorems", s["research"])
            out += (f" They make {_n(r, 'research-level result')}"
                    + (f", in {_n(rt, 'theorem')}" if rt != r else "")
                    + f" -- {'it leads' if r == 1 else 'they lead'} the report."
                    if r else " None is a research-level result.")
        o = s.get("open", 0)
        out += (f" {_n(o, 'statement')} posed this {self.kind.noun} {'is' if o == 1 else 'are'} "
                f"not yet proved.")
        if s.get("papers_read"):
            out += f" The reading covered {_n(s['papers_read'], 'new paper')}."
        if self.fields:
            out += (f" This report covers {_n(len(self.results()), 'result')} in "
                    f"{_n(len(self.fields), 'field')}.")
        return out

    def disclaimer(self) -> str:
        who = f" ({self.model})" if self.model else ""
        return (
            f"Written by a model{who} from the {self.kind.noun}'s Lean-verified results. Every "
            f"declaration named here was checked by Lean; this summary is a reading "
            f"aid and is not itself machine-checked."
        )

    def to_markdown(self) -> str:
        out = [f"# {self.title}", "",
               f"*{self.kind.adjective.capitalize()} report {self.week}, {self.span()} · "
               f"{self.minutes()} min read*", "",
               f"## The {self.kind.noun} in one minute", "", self.summary.strip(), ""]
        out += [f"- **{OUTCOMES[r['outcome']]}.** {r['headline']}. {r.get('plain', '')}"
                for r in self.results() if r["highlight"]]
        out += ["", "## Research-level results", ""]
        out += [f"- **{r['headline']}.** {r['research']}"
                for r in self.results() if r.get("research")] or [
            f"None this {self.kind.noun}: every result below is a step, a small case or a "
            f"formalization."]
        out += ["", self.numbers(), ""]
        if self.lead:
            ld = self.lead
            out += [f"## The story of the {self.kind.noun}: {ld['title']}", "",
                    ld["story"].strip(), ""]
            ex = ld.get("example")
            if ex:
                out += _md_table(ex["caption"], ex["header"], ex["rows"])
        out += ["## At a glance", "",
                "| Field | Result | Outcome | Source |", "|---|---|---|---|"]
        out += [f"| {f['name']} | {r['headline']} | {OUTCOMES[r['outcome']]} | "
                f"{r['source'] or '—'} |" for f in self.fields for r in f["results"]]
        out.append("")
        for f in self.fields:
            out += [f"## {f['name']}", "", f["context"].strip(), ""]
            for r in f["results"]:
                out += [f"### {r['headline']}", "",
                        f"*{OUTCOMES[r['outcome']]}*" + (f" · {r['source']}" if r["source"] else ""),
                        "", f"**In plain words.** {r.get('plain', '')}", "",
                        f"**Before.** {r.get('before') or r.get('question', '')}", "",
                        f"**{'What is checked' if r['outcome'] == 'formalized' else 'Now'}.** "
                        f"{r['answer']}", "",
                        f"**Why it matters.** {r['why']}", ""]
                if r["idea"]:
                    out += [f"**The idea.** {r['idea']}", ""]
                out += [f"Lean: `{r['main']}`"
                        + (f" (+{len(r['declarations']) - 1} supporting)"
                           if len(r["declarations"]) > 1 else ""), ""]
        if self.outlook:
            out += ["## Still open", ""] + [f"- {x}" for x in self.outlook] + [""]
        if self.glossary:
            out += ["## Terms", ""] + [f"- **{g['term']}**: {g['meaning']}"
                                       for g in self.glossary] + [""]
        if self.issues:
            out += ["## Unresolved checks", ""] + [f"- {x}" for x in self.issues] + [""]
        out += [f"*{self.disclaimer()}*", ""]
        if self.zh:
            out += ["---", "", self.zh_markdown()]
        elif self.zh_issues:
            out += ["## Chinese version: not kept", ""] + [f"- {x}" for x in self.zh_issues]
        return "\n".join(out)

    def zh_markdown(self) -> str:
        z = self.zh
        out = [f"# {z['title']}", "", f"*{self.week} · 中文版*", "", z["summary"], ""]
        ld = z.get("lead") or {}
        if ld:
            out += [f"## {ld['title']}", "", ld["story"], ""]
            if ld.get("header"):
                out += _md_table(ld.get("caption", ""), ld["header"], ld.get("rows") or [])
        research = [i for i, r in enumerate(self.results()) if r.get("research")]
        out += ["## 研究级成果", ""]
        out += [f"- {z['results'][i]['headline']}" for i in research] or ["本期没有研究级成果。"]
        out += ["", "## 本期结果", ""]
        out += [f"- **{ZH_OUTCOMES[r['outcome']]}** {z['results'][i]['headline']}："
                f"{z['results'][i]['plain']}" for i, r in enumerate(self.results())]
        if z.get("outlook"):
            out += ["", "## 仍未解决", ""] + [f"- {x}" for x in z["outlook"]]
        out += ["", f"*{self.zh_disclaimer()}*", ""]
        return "\n".join(out)

    def zh_disclaimer(self) -> str:
        who = f"（{self.model}）" if self.model else ""
        return (f"本文由模型{who}根据本期经 Lean 验证的结果撰写，并从英文版翻译而来。文中提到的"
                f"每个定理都经过 Lean 检查；本摘要只是阅读辅助，本身未经机器检查。")

    def news_entry(self, today: dt.date | None = None) -> dict[str, Any]:
        """The News item that points at the report's page. Dated the day it is
        published (the period's last day, after its daily), at the latest the
        day after the period ends."""
        today = today or dt.date.today()
        date = min(dt.date.fromisoformat(self.end) + dt.timedelta(days=1), today)
        lines = [f"{OUTCOMES[r['outcome']]}. {r['headline']}"
                 for r in self.results() if r["highlight"]]
        p = self.kind
        title = (f"Week of {self.span()}" if p.kind == "week" else self.span())
        return {
            "date": date.isoformat(),
            "kind": p.adjective,
            p.news_key: self.week,
            "title": f"{title}: {self.title}",
            "body": "\n\n".join([self.summary.strip(), *lines, self.numbers()]),
            "declarations": [],
            "links": [{"label": f"Read the {p.adjective} report ({self.minutes()} min)",
                       "href": f"{p.directory.name}/{self.week}/"}],
        }


def check_report(rep: WeeklyReport, m: Material) -> list[str]:
    """Everything about a report that can be checked without a model. Every
    failure is listed, so one resubmission can fix them all."""
    issues: list[str] = []
    allowed = m.names()
    srcs = m.sources_of()
    prov = m.provenance_of()

    def limit(what: str, text: str, where: str) -> None:
        n = _words(text)
        if n > LIMITS[what]:
            issues.append(f"{where}: {what} has {n} words, at most {LIMITS[what]}")

    def jargon(text: str, where: str) -> None:
        # What a reader from a shared link sees first: written out, not abbreviated.
        bad = sorted(abbreviations(text) - KNOWN_CAPS)
        if bad:
            issues.append(f"{where} is for a reader outside the field: no abbreviations "
                          f"({', '.join(bad)}); say it in everyday words")

    if not rep.title.strip():
        issues.append("the title is empty")
    limit("title", rep.title, "the report")
    if not rep.summary.strip():
        issues.append("the summary is empty")
    limit("summary", rep.summary, "the report")
    jargon(rep.title, "the title")
    jargon(rep.summary, "the summary")
    names = [f["name"] for f in rep.fields]
    known = set(m.fields())
    for f in rep.fields:
        if f["name"] not in known:
            issues.append(f"field {f['name']!r} is not one of the listed fields: "
                          + ", ".join(sorted(known)))
        if not f["results"]:
            issues.append(f"field {f['name']!r} has no results")
        limit("context", f["context"], f"field {f['name']!r}")
    dup = sorted({x for x in names if names.count(x) > 1})
    if dup:
        issues.append("one entry per field: merge " + ", ".join(dup))
    results = rep.results()
    if not results:
        issues.append("there are no results")
    period = PERIODS[m.period]
    if len(results) > period.max_results:
        issues.append(f"{len(results)} results: at most {period.max_results}; "
                      + ("merge the minor ones" if period.cover_all else "keep the most important"))
    research_names = {t.name for t in m.theorems if t.research}
    for i, r in enumerate(results, 1):
        where = f"result {i} ({r['headline'][:50]!r})"
        for k in ("headline", "plain", "before", "answer", "why"):
            if not r[k].strip():
                issues.append(f"{where}: {k} is empty")
        jargon(r["plain"], f"{where}: plain")
        for k in PROSE:
            limit(k, r[k], where)
        if r["outcome"] not in OUTCOMES:
            issues.append(f"{where}: outcome must be one of {', '.join(OUTCOMES)}")
        if not r["declarations"]:
            issues.append(f"{where} names no theorem: list the declarations it rests on")
        bad = [x for x in r["declarations"] if x not in allowed]
        if bad:
            issues.append(f"{where} lists declarations that are not among this {m.noun}'s "
                          f"theorems: {', '.join(bad[:8])}")
        if r["main"] not in r["declarations"]:
            issues.append(f"{where}: main must be one of its declarations")
        p = prov.get(r["main"], "")
        # A research-level theorem must be a `main` (below), whatever its label:
        # W45 (2026-11-08) went unpublished when one labelled lemma was both
        # required as `main` and refused as one, round after round.
        if p == "lemma" and r["main"] not in research_names:
            # Name the way out: W43 went unpublished when the writer kept the
            # lemma through every round although the result listed a theorem.
            stating = [x for x in r["declarations"] if prov.get(x, "lemma") != "lemma"]
            issues.append(f"{where}: main {r['main']} is a helper lemma; name the theorem "
                          f"that states the result"
                          + (f" -- among its declarations: {', '.join(stating[:4])}" if stating
                             else " -- none of its declarations is one: add the theorem it "
                                  "supports, or drop this result"))
        elif p in OUTCOME_OF and r["outcome"] in OUTCOMES and r["outcome"] not in OUTCOME_OF[p]:
            want = " or ".join(sorted(OUTCOME_OF[p]))
            why = {"literature": "it formalizes a published result, which is the paper's",
                   "erratum": "it shows a published claim false",
                   "original": "it is not taken from a source"}[p]
            cite = next((t.cite for t in m.theorems if t.name == r["main"]), "")
            issues.append(f"{where}: outcome {r['outcome']!r}, but its main theorem is "
                          f"labelled {p} ({why}{'; source: ' + cite if cite else ''}): "
                          f"the outcome must be {want}")
        if r["outcome"] == "formalized" and r["highlight"]:
            issues.append(f"{where}: a formalization of a published result is not a "
                          f"highlight; highlights are what is new")
        if r["source"] and not re.fullmatch(r"arXiv:\d{4}\.\d{4,5}", r["source"]):
            issues.append(f"{where}: source must be arXiv:NNNN.NNNNN or empty")
        papers = sorted({srcs[x] for x in r["declarations"] if srcs.get(x)})
        if len(papers) > 1:
            issues.append(f"{where} mixes papers ({', '.join(papers)}): one result is one "
                          f"question from one paper; split it")
        elif papers and r["source"] and r["source"] != papers[0]:
            issues.append(f"{where}: its theorems come from {papers[0]}, not {r['source']}")
    mains = {r["main"] for r in results}
    # A research-level result is a blog post, which may hold several theorems
    # (W50: 76 theorems in 55 posts): one of them as `main` covers it.
    posts: dict[str, list[str]] = {}
    for t in m.theorems:
        if t.research:
            posts.setdefault(t.post or t.name, []).append(t.name)
    covered = sum(1 for names in posts.values() if mains & set(names))
    # A week with more of them than it has results (W50: 55 against 24) is
    # held to its most important ones, as a month is.
    if period.cover_all and len(posts) <= period.max_results:
        for names in posts.values():
            if not mains & set(names):
                one = names[0] if len(names) == 1 else f"one of {', '.join(names)}"
                issues.append(f"{names[0]} is a research-level result: give it a result of its "
                              f"own, with {one} as `main`")
    # A month has more research-level results than it has room for (2026-10:
    # 20 against 8): its results are research-level ones, the most important.
    elif covered < min(period.max_results, len(posts)):
        want = min(period.max_results, len(posts))
        issues.append(f"{covered} of the results have a research-level "
                      f"theorem as `main`; {want} should: the {m.noun}'s results are its "
                      f"most important research-level ones")
    hl = sum(1 for r in results if r["highlight"])
    if not 1 <= hl <= MAX_HIGHLIGHTS:
        issues.append(f"{hl} highlights: mark between 1 and {MAX_HIGHLIGHTS}")
    issues += check_lead(rep)
    if len(rep.outlook) > MAX_OUTLOOK:
        issues.append(f"{len(rep.outlook)} outlook items: at most {MAX_OUTLOOK}")
    for x in rep.outlook:
        limit("outlook", x, "an outlook item")
    for g in rep.glossary:
        limit("meaning", g["meaning"], f"glossary term {g['term']!r}")
        if g["term"] in TERMS:
            continue
        # A paper's own term: what it stands for must come from the material,
        # or the model is guessing the expansion from the letters.
        label, sep, rest = g["meaning"].partition(":")
        label = " ".join(label.split()).lower()
        if not sep or not rest.strip():
            issues.append(f"glossary term {g['term']!r}: write it as 'what it stands for: "
                          f"what it means'")
        elif label != g["term"].lower() and label not in m.corpus().lower():
            issues.append(f"glossary term {g['term']!r}: the material never expands it as "
                          f"{label!r}; give the expansion the material uses, or start with "
                          f"the term itself ('{g['term']}: ...')")
    if rep.words() > period.max_words:
        issues.append(f"{rep.words()} words: at most {period.max_words}"
                      + (", a ten-minute read" if period.cover_all else ""))

    prose = "\n".join(rep.prose())
    if "`" in prose:
        issues.append("no backticks in the prose: theorem names belong in main and "
                      "declarations, which the page links")
    hype = sorted({x.lower() for x in _HYPE.findall(prose)})
    if hype:
        issues.append("claims of importance or priority the material cannot back: "
                      + ", ".join(repr(x) for x in hype) + ". Say what changed instead")
    if "**" in prose or re.search(r"^\s*(#|[-*] )", prose, re.M):
        issues.append("the prose must be plain text (no Markdown)")
    defined = set().union(*(abbreviations(g["term"]) for g in rep.glossary)) if rep.glossary else set()
    undefined = sorted(abbreviations(prose) - defined - set(TERMS) - KNOWN_CAPS)
    if undefined:
        issues.append("abbreviations used but not in the glossary: " + ", ".join(undefined)
                      + ". Define each there, or write the words out")
    corpus = m.corpus()
    low = corpus.lower()
    for pat, word in _SPELL:  # "Thm 7" in a citation is "Theorem 7" in prose
        low = re.sub(pat, word, low)
    refs = sorted({x for x in _REF.findall(prose) if " ".join(x.lower().split()) not in low})
    if refs:
        issues.append("references that are not in the material: " + ", ".join(refs)
                      + ". Cite a theorem or section only as the material does")
    nums = sorted({x for x in _NUM.findall(_ARXIV.sub(" ", prose)) if x not in corpus}
                  | {x.lower() for x in _NUMWORD.findall(prose) if x.lower() not in low})
    if nums:
        issues.append("numbers that are not in the material: " + ", ".join(nums)
                      + ". Give only numbers the material states")
    # An expansion is a claim too: words whose initials spell a paper's own
    # abbreviation ("bounded free justified representation" for BFJR) must be
    # the material's words, not a guess from the letters.
    # Three initials match ordinary words by chance ("to coordinated switches"
    # for TCS, "are now determined" for AND: the 2026-10 monthly report, over
    # a month of material, never got past them), so a three-letter one counts
    # only beside the abbreviation itself, in the same piece of text.
    guessed = set()
    flat = " ".join(low.replace("-", " ").split())
    for abbr in abbreviations(corpus) - set(TERMS) - KNOWN_CAPS:
        letters = [c.lower() for c in abbr if c.isalpha()]
        if len(letters) < 3:
            continue
        pat = r"\b" + r"[\w']*[\s-]+".join(re.escape(c) for c in letters) + r"[\w']*"
        beside = re.compile(rf"(?<!\w){re.escape(abbr)}(?!\w)")
        for piece in rep.prose():
            if len(letters) == 3 and not beside.search(piece):
                continue
            for hit in re.finditer(pat, piece, re.I):
                phrase = " ".join(hit.group(0).lower().replace("-", " ").split())
                if phrase not in flat:
                    guessed.add(f"{hit.group(0)!r} for {abbr}")
    if guessed:
        issues.append("expansions of abbreviations that the material does not give: "
                      + "; ".join(sorted(guessed)) + ". Use the abbreviation, or the "
                      "material's own words")
    unknown = sorted((_arxiv(prose) | _arxiv(" ".join(r["source"] for r in results)))
                     - m.arxiv_ids())
    if unknown:
        issues.append("arXiv numbers that are not in the material: " + ", ".join(unknown))
    covered = set(rep.declarations())
    for a in m.announcements if period.cover_all else []:
        decls = [x for x in a.get("declarations") or [] if x in allowed]
        if decls and not covered & set(decls):
            issues.append(f"the announcement {a.get('title', '')[:80]!r} is not covered: "
                          f"add a result resting on e.g. {', '.join(decls[:3])}")
    every = prose + "\n" + "\n".join(g["meaning"] for g in rep.glossary)
    if re.search(r"\bet al\b", every, re.I):
        issues.append('"et al." names authors: cite the paper by arXiv number instead')
    named = sorted(a for a in m.authors if a in every)
    if named:
        issues.append("names researchers (" + ", ".join(named[:5]) + "): cite papers "
                      "by arXiv number and title, never by author")
    return issues


def check_lead(rep: WeeklyReport) -> list[str]:
    """The story of the week: one highlight, told without abbreviations, with
    at most a small table."""
    issues: list[str] = []
    ld = rep.lead or {}
    if not ld.get("story", "").strip() or not ld.get("title", "").strip():
        return ["the story of the week is missing: give lead.title and lead.story"]
    r = next((r for r in rep.results() if r["main"] == ld.get("main")), None)
    if r is None:
        issues.append(f"lead.main {ld.get('main')!r} is not the main theorem of any result")
    elif not r["highlight"] or r["outcome"] == "formalized":
        issues.append("the story of the week tells a highlighted result, never a "
                      "formalization")
    for what, text in (("lead_title", ld["title"]), ("story", ld["story"])):
        n = _words(text)
        if n > LIMITS[what]:
            issues.append(f"the story: {what} has {n} words, at most {LIMITS[what]}")
        bad = sorted(abbreviations(text) - KNOWN_CAPS)
        if bad:
            issues.append(f"the story ({what}) is for a reader outside the field: no "
                          f"abbreviations ({', '.join(bad)}); say it in everyday words")
    ex = ld.get("example")
    if ex:
        header, rows = ex.get("header") or [], ex.get("rows") or []
        if not 2 <= len(header) <= MAX_TABLE or not 1 <= len(rows) <= MAX_TABLE:
            issues.append(f"the story's example: 2 to {MAX_TABLE} columns and 1 to "
                          f"{MAX_TABLE} rows, or no example")
        if any(len(row) != len(header) for row in rows):
            issues.append("the story's example: every row has one cell per column")
        long = [c for row in [header, *rows] for c in row if _words(c) > LIMITS["cell"]]
        if long:
            issues.append(f"the story's example: cells of at most {LIMITS['cell']} words "
                          f"({long[0][:40]!r})")
        if _words(ex.get("caption", "")) > LIMITS["caption"] or not ex.get("caption"):
            issues.append(f"the story's example needs a caption of at most "
                          f"{LIMITS['caption']} words")
    return issues


def glossary(rep: WeeklyReport, mine: list[dict[str, str]]) -> list[dict[str, str]]:
    """The model's glossary with the standard terms put right: a standard term
    the prose uses gets the definition in `TERMS`, whether or not the model
    listed it; a term no abbreviation in the prose needs is dropped."""
    used = abbreviations("\n".join(rep.prose()))
    std = {t for t in used if t in TERMS}
    while True:  # PJR+ is explained by PJR, EEF1 by EF1: those come along
        more = {t for x in std for t in abbreviations(TERMS[x]) if t in TERMS} - std
        if not more:
            break
        std |= more
    out = {t: TERMS[t] for t in std}
    for g in mine:
        a = abbreviations(g["term"])
        if a and a <= set(TERMS):
            continue  # the standard definitions are already in
        if a & used or g["term"] in used:
            out.setdefault(g["term"], g["meaning"])
    return [{"term": k, "meaning": v} for k, v in sorted(out.items(), key=lambda kv: kv[0].lower())]


def _s(x: Any) -> str:
    return " ".join(str(x or "").split())


def _md_table(caption: str, header: list[str], rows: list[list[str]]) -> list[str]:
    """A Markdown table under its italic caption, then a blank line."""
    return ([f"*{caption}*", "", "| " + " | ".join(header) + " |", "|" + "---|" * len(header)]
            + ["| " + " | ".join(row) + " |" for row in rows] + [""])


def _para(x: Any) -> str:
    """Text in paragraphs: blank lines kept, all other whitespace collapsed."""
    return "\n\n".join(p for p in (_s(q) for q in re.split(r"\n\s*\n", str(x or ""))) if p)


def _table(ex: Any) -> dict[str, Any] | None:
    if not isinstance(ex, dict):
        return None
    header = [_s(c) for c in ex.get("header") or []]
    rows = [[_s(c) for c in row] for row in ex.get("rows") or [] if isinstance(row, list)]
    if not header and not rows:
        return None
    return {"caption": _s(ex.get("caption")), "header": header, "rows": rows}


def _lead(a: Any) -> dict[str, Any]:
    if not isinstance(a, dict):
        return {}
    out = {"main": _s(a.get("main")).strip("`"), "title": _s(a.get("title")),
           "story": _para(a.get("story"))}
    if ex := _table(a.get("example")):
        out["example"] = ex
    return out


_REVIEW_SCHEMA = {
    "type": "object",
    "properties": {
        "problems": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "result": {"type": "integer", "description": "the result's number, "
                               "or 0 for the story of the week"},
                    "field": {"type": "string", "enum": ["outcome", *PROSE, "story"]},
                    "problem": {**_STR, "description": "what is wrong, and what is right"},
                    "quote": {**_STR, "description": "the sentence of the material that "
                              "shows it, copied exactly"},
                },
                "required": ["result", "field", "problem", "quote"],
            },
        },
    },
    "required": ["problems"],
}


class WeeklyReviewer(Agent):
    """Reads a report's cards against the material, the way the round trip
    reads a formalization against its English: a second reading by a model
    that did not write it. What it may report is limited to what it can quote."""

    name = "weekly_review"

    def __init__(self, cfg: Config, llm, store: Store, *, log=None):
        super().__init__(cfg, interpreter_spec(cfg), llm, store, log=log)
        self._found: list[dict] = []
        self._corpus = ""

    def system_prompt(self) -> str:
        return WEEKLY_REVIEW_SYSTEM

    def tools(self) -> list[Tool]:
        return [Tool("submit_review", "Submit the problems found, each with an exact "
                     "quote from the material; an empty list if there are none.",
                     _REVIEW_SCHEMA, self._submit)]

    def _submit(self, a: dict) -> ToolOutcome:
        corpus = _s(self._corpus).lower()
        self._found = []
        for p in a.get("problems") or []:
            if not isinstance(p, dict):
                continue
            quote = _s(p.get("quote")).lower().strip(" .\"'")
            if len(quote) < 12 or quote not in corpus:
                continue  # unquotable: the reviewer may be the one mistaken
            self._found.append(p)
        return ToolOutcome("Recorded.", done=True)

    def review(self, rep: WeeklyReport, m: Material) -> list[str]:
        self._corpus = m.corpus()
        cards = []
        if rep.lead:
            ld = rep.lead
            cards += [f"Result 0, the story of the {m.noun} (it tells the result whose "
                      f"main theorem is {ld.get('main')}). {ld.get('title', '')}",
                      *(f"  {x}" for x in rep.lead_text()[1:]), ""]
        for i, r in enumerate(rep.results(), 1):
            cards += [f"Result {i}. [{r['outcome']}] {r['headline']}",
                      f"  plain: {r['plain']}", f"  before: {r['before']}",
                      f"  answer: {r['answer']}",
                      f"  why: {r['why']}", f"  idea: {r['idea']}",
                      f"  rests on: {', '.join(r['declarations'])}", ""]
        prompt = ("### The report's results\n\n" + "\n".join(cards)
                  + "\n\n### The material\n\n" + self._corpus)
        self._found = []
        if m.period == "month":  # as the writer: high thinking fills the output
            self.spec = replace(self.spec, effort="medium")
        run = self.run(prompt, max_turns=3)
        results = rep.results()
        out = []
        if not run.ok and not self._found:
            # Not a pass: a review cut off every turn found nothing because it
            # said nothing (2026-10's monthly review, turn 1 cut off at 32k).
            return [f"the review did not finish ({run.reason}); submit again"]
        for p in self._found:
            k = p.get("result")
            head = (results[k - 1]["headline"][:60] if isinstance(k, int) and 0 < k <= len(results)
                    else "the story" if k == 0 else "?")
            out.append(f"review, result {k} ({head!r}), {p.get('field')}: "
                       f"{' '.join(str(p.get('problem', '')).split())} -- the material "
                       f"says: \"{' '.join(str(p.get('quote', '')).split())}\"")
        return out


class WeeklyReporter(Agent):
    """Writes one week's report from the material `gather` assembled."""

    name = "weekly"

    def __init__(self, cfg: Config, llm, store: Store, *, language: str | None = None,
                 log=None):
        super().__init__(cfg, interpreter_spec(cfg), llm, store, log=log)
        self.language = language or cfg.interpreter_language
        self._m: Material | None = None
        self._rep: WeeklyReport | None = None

    def system_prompt(self) -> str:
        # Not str.format: the prompt is full of braces in its examples.
        return WEEKLY_SYSTEM.replace("{standard}", ", ".join(TERMS))

    def tools(self) -> list[Tool]:
        return [Tool(
            "submit_weekly_report",
            "Submit the weekly report. It is checked mechanically before it is "
            "accepted: word limits, field names, outcomes, every declaration one of "
            "this week's theorems, every arXiv number from the material, every "
            "announcement covered, every abbreviation in the glossary, no researcher "
            "named. A refused report comes back with all the reasons; fix them and "
            "submit again.",
            _SCHEMA,
            self._submit,
        )]

    def _submit(self, a: dict) -> ToolOutcome:
        rep, m = self._rep, self._m
        assert rep is not None and m is not None, "submit_weekly_report outside write()"
        rep.rounds += 1
        rep.title = _s(a.get("title"))
        rep.summary = _s(a.get("summary"))
        rep.lead = _lead(a.get("lead"))
        rep.outlook = [_s(x) for x in a.get("outlook") or [] if _s(x)]
        mine = [{"term": _s(g.get("term")), "meaning": _s(g.get("meaning"))}
                for g in a.get("glossary") or [] if isinstance(g, dict) and g.get("term")]
        research = {t.name: t.research for t in m.theorems if t.research}
        tiers = {t.name: t.tier for t in m.theorems if t.research}
        rep.fields = []
        for f in a.get("fields") or []:
            if not isinstance(f, dict):
                continue
            results = []
            for r in f.get("results") or []:
                if not isinstance(r, dict):
                    continue
                decls = list(dict.fromkeys(
                    _s(x).strip("`") for x in r.get("declarations") or [] if _s(x)))
                main = _s(r.get("main")).strip("`")
                if main and main not in decls:
                    decls.insert(0, main)
                src = _s(r.get("source"))
                if src and _ARXIV.fullmatch(src):
                    src = "arXiv:" + src
                results.append({
                    **{k: _s(r.get(k)) for k in PROSE},
                    "outcome": _s(r.get("outcome")).lower(),
                    "source": src,
                    "main": main or (decls[0] if decls else ""),
                    "declarations": decls,
                    "highlight": bool(r.get("highlight")),
                    "research": research.get(main or (decls[0] if decls else ""), ""),
                    "tier": tiers.get(main or (decls[0] if decls else ""), ""),
                })
            rep.fields.append({"name": _s(f.get("name")), "context": _s(f.get("context")),
                               "results": results})
        rep.glossary = glossary(rep, mine)
        rep.issues = check_report(rep, m)
        if not rep.issues and self.cfg.weekly_review:
            rep.issues = WeeklyReviewer(self.cfg, self.llm, self.store,
                                        log=self.log).review(rep, m)
        if not rep.issues:
            return ToolOutcome("Accepted.", done=True, result=rep)
        self.log(f"weekly: submission {rep.rounds} failed {len(rep.issues)} check(s)")
        if rep.rounds >= self._max_rounds():
            return ToolOutcome("Recorded with unresolved issues.", done=True, result=rep)
        return ToolOutcome(
            "Refused -- the report failed these checks:\n"
            + "\n".join(f"- {x}" for x in rep.issues)
            + "\n\nFix all of them and call `submit_weekly_report` again with the "
            "whole report.",
            is_error=True,
        )

    def _max_rounds(self) -> int:
        # A month's material is four weeks': each fix of a card the review
        # refuses risks a new slip, and 2026-10 ended five rounds two cards short.
        extra = 3 if self._m is not None and self._m.period == "month" else 0
        return max(1, self.cfg.weekly_max_rounds) + extra

    def write(self, m: Material) -> WeeklyReport:
        rep = WeeklyReport(
            week=m.week, start=m.start.isoformat(), end=m.end.isoformat(),
            partial=m.partial, period=m.period, language=self.language, model=self.spec.model,
            generated=dt.date.today().isoformat(), stats=m.stats(),
        )
        self._m, self._rep = m, rep
        if m.period == "month":
            # High thinking over a month's material fills the whole output budget
            # before the tool call (2026-10: 30.7k of 32k tokens, every turn).
            self.spec = replace(self.spec, effort="medium")
        # The whole report goes out in one tool call, after the thinking: W44
        # and W45 (2026-11-08: three replies of 32k thinking, nothing
        # submitted, no report) ran out at the verifier's 32k.
        self.spec = replace(self.spec, max_tokens=max(self.spec.max_tokens, 64000))
        # Room for a cut-off or a nudge between submissions, not only the
        # submissions themselves: W43 stopped after 3 of 5.
        run = self.run(render_material(m, self.language),
                       max_turns=2 * self._max_rounds() + 2)
        if not run.ok and not rep.fields:
            rep.issues = [f"no report was submitted ({run.reason})"]
        elif not run.ok:
            self.log(f"weekly: the writer stopped after {rep.rounds} submission(s): {run.reason}")
        # Already Chinese: nothing to translate.
        chinese = self.language.strip().lower() in ("chinese", "中文", "zh")
        if rep.ok and self.cfg.weekly_chinese and not chinese:
            WeeklyTranslator(self.cfg, self.llm, self.store, log=self.log).translate(rep, m)
        return rep


# ---------------------------------------------------------------- Chinese
_CJK = re.compile(r"[\u4e00-\u9fff]")
# Numbers as Chinese text writes them: a CJK character is a word character,
# so the English pattern's boundaries would miss "有13824个".
_ZH_NUM = re.compile(r"(?<![\d.,/])\d[\d,]*(?:[./]\d+)*")
_ZH_HYPE = re.compile(r"突破|里程碑|划时代|史无前例|惊人|重磅|颠覆|首次|首个|第一次")
_TEXT = {**_STR, "description": "in Chinese"}
_ZH_SCHEMA = {
    "type": "object",
    "properties": {
        "title": {**_STR, "description": f"at most {ZH_LIMITS['title']} characters"},
        "summary": {**_STR, "description": f"at most {ZH_LIMITS['summary']} characters"},
        "lead": {
            "type": "object",
            "properties": {
                "title": {**_STR, "description": f"at most {ZH_LIMITS['lead_title']} characters"},
                "story": {**_STR, "description": "the same paragraphs, separated by a blank "
                          f"line; at most {ZH_LIMITS['story']} characters"},
                "caption": {**_STR, "description": "the example's caption, or empty when "
                            "the story has no example"},
                "header": {"type": "array", "items": _STR},
                "rows": {"type": "array", "items": {"type": "array", "items": _STR}},
            },
            "required": ["title", "story"],
        },
        "results": {
            "type": "array",
            "description": "one per numbered result, in order",
            "items": {
                "type": "object",
                "properties": {
                    "n": {"type": "integer"},
                    "headline": {**_STR, "description": f"at most {ZH_LIMITS['headline']} "
                                 "characters"},
                    "plain": {**_STR, "description": f"at most {ZH_LIMITS['plain']} characters"},
                },
                "required": ["n", "headline", "plain"],
            },
        },
        "outlook": {"type": "array", "items": _TEXT, "description": "one per English item"},
        "glossary": {
            "type": "array",
            "description": "the abbreviations the Chinese text keeps, explained in Chinese",
            "items": {"type": "object", "properties": {"term": _STR, "meaning": _TEXT},
                      "required": ["term", "meaning"]},
        },
    },
    "required": ["title", "summary", "lead", "results", "outlook"],
}


def render_for_translation(rep: WeeklyReport) -> str:
    out = [f"Translate the short layers of the {rep.kind.adjective} report {rep.week} "
           "into Chinese.", "", f"title: {rep.title}", f"summary: {rep.summary}", ""]
    ld = rep.lead
    out += ["## The story", f"title: {ld['title']}", "story:", ld["story"], ""]
    if ex := ld.get("example"):
        out += [f"example caption: {ex['caption']}",
                "example header: " + json.dumps(ex["header"], ensure_ascii=False),
                "example rows: " + json.dumps(ex["rows"], ensure_ascii=False), ""]
    out += ["## The results"]
    for i, r in enumerate(rep.results(), 1):
        out += [f"{i}. {r['headline']}  (outcome, shown by the page beside the headline: "
                f"{ZH_OUTCOMES[r['outcome']]})",
                f"   plain: {r['plain']}", f"   now: {r['answer']}"]
    out += ["", "## Still open"] + [f"- {x}" for x in rep.outlook]
    if rep.glossary:
        out += ["", "## Terms (English)"] + [f"- {g['term']}: {g['meaning']}"
                                             for g in rep.glossary]
    return "\n".join(out)


def _zh_numbers(text: str) -> set[str]:
    return {x.replace(",", "") for x in _ZH_NUM.findall(_ARXIV.sub(" ", text))
            if len(x.replace(",", "")) > 1}


def check_zh(z: dict[str, Any], rep: WeeklyReport, m: Material) -> list[str]:
    """The Chinese version says what the checked English says: every result,
    in order; the same numbers; the same arXiv numbers; no names; no
    abbreviation the English does not define."""
    issues: list[str] = []
    results = rep.results()

    def text(where: str, x: str, limit: str) -> None:
        if not x.strip():
            issues.append(f"{where} is empty")
        elif not _CJK.search(x):
            issues.append(f"{where} is not in Chinese")
        elif len(x) > ZH_LIMITS[limit]:
            issues.append(f"{where} has {len(x)} characters, at most {ZH_LIMITS[limit]}")

    text("title", z["title"], "title")
    text("summary", z["summary"], "summary")
    ld = z["lead"]
    text("lead.title", ld.get("title", ""), "lead_title")
    text("lead.story", ld.get("story", ""), "story")
    ex = rep.lead.get("example")
    if ex:
        if (len(ld.get("header") or []) != len(ex["header"])
                or [len(r) for r in ld.get("rows") or []] != [len(r) for r in ex["rows"]]):
            issues.append("the example's table must keep the English table's shape: "
                          f"{len(ex['header'])} columns, {len(ex['rows'])} rows")
        # Every number, the single digits too: a table is mostly small numbers.
        cells = lambda h, rs: [sorted(x.replace(",", "") for x in _ZH_NUM.findall(c))
                               for c in [*h, *(c for r in rs for c in r)]]
        if cells(ld.get("header") or [], ld.get("rows") or []) != cells(ex["header"], ex["rows"]):
            issues.append("the example's table must keep every number of the English table, "
                          "cell for cell")
        text("lead.caption", ld.get("caption", ""), "caption")
    elif ld.get("header") or ld.get("rows"):
        issues.append("the English story has no example: leave header and rows empty")
    if [r.get("n") for r in z["results"]] != list(range(1, len(results) + 1)):
        issues.append(f"results: one per English result, numbered 1 to {len(results)}, in order")
    for r in z["results"]:
        text(f"result {r.get('n')} headline", r["headline"], "headline")
        text(f"result {r.get('n')} plain", r["plain"], "plain")
    if len(z["outlook"]) != len(rep.outlook):
        issues.append(f"outlook: {len(rep.outlook)} items, one per English item")
    for i, x in enumerate(z["outlook"], 1):
        text(f"outlook item {i}", x, "outlook")
    for g in z["glossary"]:
        text(f"glossary term {g['term']!r}", g["meaning"], "meaning")
        # A paper's own term: the English gives no expansion, so a Chinese one
        # would be a guess from the letters.
        if g["term"] not in TERMS and not re.match(re.escape(g["term"]) + r"\s*[：:]",
                                                   g["meaning"]):
            issues.append(f"glossary term {g['term']!r}: start with the term itself "
                          f"('{g['term']}：……'); never guess what its letters stand for")

    prose = "\n".join(zh_prose(z))
    every = prose + "\n" + "\n".join(g["meaning"] for g in z["glossary"])
    english = "\n".join(rep.prose()).replace(",", "") + "\n" + m.corpus().replace(",", "")
    nums = sorted(x for x in _zh_numbers(every) if x not in english)
    if nums:
        issues.append("numbers the English report does not state: " + ", ".join(nums)
                      + ". Keep the English numbers exactly; write them in digits")
    unknown = sorted(_arxiv(every) - m.arxiv_ids())
    if unknown:
        issues.append("arXiv numbers that are not in the English: " + ", ".join(unknown))
    defined = set(TERMS) | KNOWN_CAPS
    for g in rep.glossary:
        defined |= abbreviations(g["term"]) | {g["term"]}
    undefined = sorted(abbreviations(prose) - defined)
    if undefined:
        issues.append("abbreviations the English report does not define: "
                      + ", ".join(undefined) + ". Write them out in Chinese")
    if "`" in every or "**" in every or re.search(r"^\s*(#|[-*] )", every, re.M):
        issues.append("plain text only: no Markdown, no backticks")
    hype = sorted(set(_ZH_HYPE.findall(every)))
    if hype:
        issues.append("claims of importance or priority the English does not make: "
                      + "、".join(hype))
    named = sorted(a for a in m.authors if a in every)
    if named or re.search(r"\bet al\b|等人", every, re.I):
        issues.append("names researchers (" + ", ".join(named[:5]) + "): never name an "
                      "author, in any script; cite the paper by its arXiv number")
    return issues


def zh_prose(z: dict[str, Any]) -> list[str]:
    ld = z.get("lead") or {}
    out = [z.get("title", ""), z.get("summary", ""), ld.get("title", ""), ld.get("story", ""),
           ld.get("caption", ""), " ".join(ld.get("header") or []),
           *(" ".join(r) for r in ld.get("rows") or []),
           *(x for r in z.get("results") or [] for x in (r["headline"], r["plain"])),
           *z.get("outlook", [])]
    return [x for x in out if x]


class WeeklyTranslator(Agent):
    """Puts the short layers of a checked report into Chinese, for readers who
    will share it in Chinese. It translates what passed the checks rather
    than writing from the material, so what it may say is what the English
    says; `check_zh` holds it to that."""

    name = "weekly_zh"

    def __init__(self, cfg: Config, llm, store: Store, *, log=None):
        super().__init__(cfg, interpreter_spec(cfg), llm, store, log=log)
        self._rep: WeeklyReport | None = None
        self._m: Material | None = None
        self._rounds = 0

    def system_prompt(self) -> str:
        return WEEKLY_ZH_SYSTEM

    def tools(self) -> list[Tool]:
        return [Tool("submit_chinese", "Submit the Chinese version. It is checked "
                     "mechanically: every result in order, the English numbers and arXiv "
                     "numbers only, no names, no undefined abbreviations, the length "
                     "limits. A refusal lists every reason; fix them and submit again.",
                     _ZH_SCHEMA, self._submit)]

    def _submit(self, a: dict) -> ToolOutcome:
        rep, m = self._rep, self._m
        assert rep is not None and m is not None, "submit_chinese outside translate()"
        self._rounds += 1
        ld = a.get("lead") if isinstance(a.get("lead"), dict) else {}
        lead = {"title": _s(ld.get("title")), "story": _para(ld.get("story"))}
        if rep.lead.get("example"):
            lead |= {"caption": _s(ld.get("caption")),
                     "header": [_s(c) for c in ld.get("header") or []],
                     "rows": [[_s(c) for c in row] for row in ld.get("rows") or []
                              if isinstance(row, list)]}
        z = {
            "title": _s(a.get("title")),
            "summary": _s(a.get("summary")),
            "lead": lead,
            # The page prints the outcome beside the headline; a copy inside it goes.
            "results": [{"n": r.get("n"), "headline": re.sub(r"^\s*[\[【(（][^\]】)）]{1,8}[\]】)）]\s*",
                                                             "", _s(r.get("headline"))),
                         "plain": _s(r.get("plain"))}
                        for r in a.get("results") or [] if isinstance(r, dict)],
            "outlook": [_s(x) for x in a.get("outlook") or [] if _s(x)],
            "glossary": [{"term": _s(g.get("term")), "meaning": _s(g.get("meaning"))}
                         for g in a.get("glossary") or []
                         if isinstance(g, dict) and _s(g.get("term"))],
        }
        issues = check_zh(z, rep, m)
        if not issues:
            used = abbreviations("\n".join(zh_prose(z)))
            mine = {g["term"]: g["meaning"] for g in z["glossary"]}
            eng = {g["term"]: g["meaning"] for g in rep.glossary}
            # A term the Chinese keeps is explained in Chinese if the model did,
            # else in the English the report already checked.
            z["glossary"] = [{"term": t, "meaning": mine.get(t) or eng.get(t) or TERMS.get(t, "")}
                             for t in sorted(eng.keys() | (used & set(TERMS)), key=str.lower)
                             if abbreviations(t) & used or t in used]
            for r in z["results"]:
                r.pop("n", None)
            rep.zh, rep.zh_issues = z, []
            return ToolOutcome("Accepted.", done=True)
        rep.zh_issues = issues
        self.log(f"weekly_zh: submission {self._rounds} failed {len(issues)} check(s)")
        if self._rounds >= max(1, self.cfg.weekly_max_rounds):
            return ToolOutcome("Recorded with unresolved issues.", done=True)
        return ToolOutcome("Refused -- the Chinese version failed these checks:\n"
                           + "\n".join(f"- {x}" for x in issues)
                           + "\n\nFix all of them and call `submit_chinese` again with "
                           "the whole translation.", is_error=True)

    def translate(self, rep: WeeklyReport, m: Material) -> WeeklyReport:
        """Fills `rep.zh`, or leaves it empty with the reasons in `rep.zh_issues`."""
        self._rep, self._m, self._rounds = rep, m, 0
        rep.zh = {}
        try:
            run = self.run(render_for_translation(rep), max_turns=self.cfg.weekly_max_rounds + 2)
            if not rep.zh and not rep.zh_issues:
                rep.zh_issues = [f"no Chinese version was submitted ({run.reason})"]
        except Exception as e:  # the English report stands without it
            rep.zh, rep.zh_issues = {}, [f"translation failed: {type(e).__name__}: {e}"]
        if rep.zh_issues:
            self.log("weekly_zh: Chinese version not kept: " + "; ".join(rep.zh_issues))
        return rep


# ---------------------------------------------------------------- storage
def load_news(root: Path) -> list[dict]:
    path = root / NEWS_PATH
    return json.loads(path.read_text(encoding="utf-8"))["entries"] if path.is_file() else []


def report_path(root: Path, week: str, period: str = "week") -> Path:
    return root / PERIODS[period].directory / f"{week}.json"


def save(root: Path, rep: WeeklyReport, *, today: dt.date | None = None) -> list[Path]:
    """Write the report where the site reads it and put its News item in
    place of any earlier one for the same week. Returns the files written."""
    if not rep.ok:
        raise ValueError("refusing to publish a report that failed its checks: "
                         + "; ".join(rep.issues))
    path = report_path(root, rep.week, rep.period)
    path.parent.mkdir(parents=True, exist_ok=True)
    # The site is built without this package, so what it prints that is
    # computed here is stored alongside the report rather than recomputed there.
    page = {**rep.to_json(), "numbers": rep.numbers(), "disclaimer": rep.disclaimer(),
            "minutes": rep.minutes(), "short_minutes": rep.short_minutes(),
            "outcomes": OUTCOMES}
    if rep.zh:
        page |= {"zh_disclaimer": rep.zh_disclaimer(), "zh_outcomes": ZH_OUTCOMES}
    path.write_text(json.dumps(site_words(page), ensure_ascii=False, indent=1) + "\n",
                    encoding="utf-8")
    news = root / NEWS_PATH
    data = json.loads(news.read_text(encoding="utf-8"))
    p = rep.kind
    data["entries"] = [e for e in data["entries"]
                       if not (e.get("kind") == p.adjective and e.get(p.news_key) == rep.week)]
    data["entries"].insert(0, site_words(rep.news_entry(today)))
    news.write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    return [path, news]
