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
still open. The report is laid out for that reader:

    the week in one minute   a summary and the three to five highlights
    at a glance              every result in one line: field, outcome, source
    by field                 what the week changed in each area, then one short
                             card per result -- the question, what was shown,
                             why it matters, the idea -- with its Lean links
    still open, terms        the open questions; every abbreviation, defined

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
News section links to it. `aftd daily` writes the previous week's report on
`weekly_weekday` (Monday by default) and the previous month's on `monthly_day`
(the 1st by default).
"""

from __future__ import annotations

import datetime as dt
import json
import math
import re
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from ..config import TRUSTED_AXIOMS, Config
from ..kb import Node, Store
from .base import Agent, Tool, ToolOutcome
from .interpreter import Interpretation, interpreter_spec
from .prompts import WEEKLY_REVIEW_SYSTEM, WEEKLY_SYSTEM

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


PERIODS = {
    "week": Period("week", "week", "weekly", WEEKLY_DIR, "week"),
    "month": Period("month", "month", "monthly", MONTHLY_DIR, "month"),
}
FORMAT = 2  # the report layout below; the site refuses any other

MAX_PER_GROUP = 40  # theorems listed per source in the prompt

# A ten-minute read: about 200 words a minute for technical prose.
WORDS_PER_MINUTE = 200
MAX_WORDS = 2000  # the prose; the glossary is for looking up, not reading through
MAX_RESULTS = 24
MAX_HIGHLIGHTS = 5
MAX_OUTLOOK = 5
# Words per field of the report. A card that runs past these is a paragraph
# again, and the reader is back to digging the result out of it.
LIMITS = {
    "title": 16,
    "summary": 90,
    "context": 50,
    "headline": 16,
    "question": 35,
    "answer": 45,
    "why": 30,
    "idea": 30,
    "outlook": 30,
    "meaning": 40,
}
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
        ids = set(self.titles)
        for t in self.theorems:
            ids |= _arxiv(t.source) | _arxiv(t.informal)
        for a in self.announcements + self.context:
            ids |= _arxiv(a.get("body", "")) | _arxiv(json.dumps(a.get("links") or []))
        for _, src in self.new_problems:
            ids |= _arxiv(src)
        return ids | {a for a, _ in self.papers}

    def stats(self) -> dict[str, int]:
        prov = [t.provenance for t in self.theorems]
        return {
            **{k: prov.count(k) for k in ("original", "erratum", "literature", "lemma")},
            "theorems": len(self.theorems),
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
    week_nodes: list[Node] = []
    for n in store.nodes(status="proved"):
        if n.kind != "theorem" or not _clean(n):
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

    for n in sorted(week_nodes, key=lambda n: (n.proved_seq, n.name)):
        it = Interpretation.of(n)
        m.theorems.append(Theorem(
            name=n.name, topic=n.topic, informal=n.informal,
            source=_source_of(n, problems),
            sketch=it.summary if it is not None and it.ok else "",
            provenance=str(n.meta.get("provenance") or ""),
            cite=" ".join(str(n.meta.get("source") or "").split()),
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
        wanted |= _arxiv(a.get("body", "")) | _arxiv(json.dumps(a.get("links") or []))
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
                     f"week, read {w}. It summarises the whole {w}; with more results "
                     f"than a week, merge the minor ones and keep to the same limits.")
    parts += [
        "",
        f"### The {w}'s numbers (computed; printed with the report)",
        f"- theorems Lean accepted: {st['theorems']}",
        f"- papers they come from: {st['sources']}; topics: {st['topics']}",
        f"- announcements published: {st['announcements']}",
        f"- statements posed this {w} and still unproved: {st['open']}",
        f"- new papers read: {st['papers_read']}",
        f"- by provenance: {st['original']} original, {st['erratum']} errata, "
        f"{st['literature']} formalizations of published results, {st['lemma']} helper lemmas",
    ]
    if m.partial:
        parts.append(f"- the {w} is not over: this is the report so far")
    parts += ["", "### Fields (use exactly these names for `fields[].name`)"]
    parts += [f"- {f}" for f in m.fields()]
    parts += ["", f"### Announcements published this {w} (cover every one)"]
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
        ts = sorted(ts, key=lambda t: t.provenance == "lemma")
        for t in ts[:MAX_PER_GROUP]:
            label = t.provenance or "unlabelled"
            if t.cite and t.provenance != "lemma":
                label += f"; source: {_clip(t.cite, 160)}"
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
        "question": {**_STR, "description": "the question as it stood, for a reader "
                     f"outside the field; at most {LIMITS['question']} words"},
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
    "required": ["headline", "outcome", "question", "answer", "why", "main",
                 "declarations", "highlight"],
}
_SCHEMA = {
    "type": "object",
    "properties": {
        "title": {**_STR, "description": "the week's main results in one line; at most "
                  f"{LIMITS['title']} words"},
        "summary": {**_STR, "description": "the week in one minute: what was settled, "
                    f"in plain words; at most {LIMITS['summary']} words"},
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
    "required": ["title", "summary", "fields", "outlook", "glossary"],
}
PROSE = ("headline", "question", "answer", "why", "idea")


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
    fields: list[dict[str, Any]] = field(default_factory=list)
    outlook: list[str] = field(default_factory=list)
    glossary: list[dict[str, str]] = field(default_factory=list)
    stats: dict[str, int] = field(default_factory=dict)
    issues: list[str] = field(default_factory=list)
    rounds: int = 0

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

    def prose(self) -> list[str]:
        """Every piece of text a reader reads, the glossary aside."""
        out = [self.title, self.summary, *self.outlook]
        for f in self.fields:
            out += [f["name"], f["context"]] + [r[k] for r in f["results"] for k in PROSE]
        return [x for x in out if x]

    def words(self) -> int:
        return sum(_words(x) for x in self.prose())

    def minutes(self) -> int:
        return max(1, math.ceil(self.words() / WORDS_PER_MINUTE))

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
        out += [f"- **{OUTCOMES[r['outcome']]}.** {r['headline']}"
                for r in self.results() if r["highlight"]]
        out += ["", self.numbers(), "", "## At a glance", "",
                "| Field | Result | Outcome | Source |", "|---|---|---|---|"]
        out += [f"| {f['name']} | {r['headline']} | {OUTCOMES[r['outcome']]} | "
                f"{r['source'] or '—'} |" for f in self.fields for r in f["results"]]
        out.append("")
        for f in self.fields:
            out += [f"## {f['name']}", "", f["context"].strip(), ""]
            for r in f["results"]:
                out += [f"### {r['headline']}", "",
                        f"*{OUTCOMES[r['outcome']]}*" + (f" · {r['source']}" if r["source"] else ""),
                        "", f"**The question.** {r['question']}", "",
                        f"**{'What is checked' if r['outcome'] == 'formalized' else 'What we showed'}.** "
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
        return "\n".join(out)

    def news_entry(self, today: dt.date | None = None) -> dict[str, Any]:
        """The News item that points at the report's page. Dated the day after
        the period ends (when the run after it publishes it), or today if earlier."""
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

    if not rep.title.strip():
        issues.append("the title is empty")
    limit("title", rep.title, "the report")
    if not rep.summary.strip():
        issues.append("the summary is empty")
    limit("summary", rep.summary, "the report")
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
    if len(results) > MAX_RESULTS:
        issues.append(f"{len(results)} results: at most {MAX_RESULTS}; merge the minor ones")
    for i, r in enumerate(results, 1):
        where = f"result {i} ({r['headline'][:50]!r})"
        for k in ("headline", "question", "answer", "why"):
            if not r[k].strip():
                issues.append(f"{where}: {k} is empty")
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
        if p == "lemma":
            issues.append(f"{where}: main {r['main']} is a helper lemma; name the theorem "
                          f"that states the result")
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
    hl = sum(1 for r in results if r["highlight"])
    if not 1 <= hl <= MAX_HIGHLIGHTS:
        issues.append(f"{hl} highlights: mark between 1 and {MAX_HIGHLIGHTS}")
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
    if rep.words() > MAX_WORDS:
        issues.append(f"{rep.words()} words: at most {MAX_WORDS}, a ten-minute read")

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
    guessed = set()
    for abbr in abbreviations(corpus) - set(TERMS) - KNOWN_CAPS:
        letters = [c.lower() for c in abbr if c.isalpha()]
        if len(letters) < 3:
            continue
        pat = r"\b" + r"[\w']*[\s-]+".join(re.escape(c) for c in letters) + r"[\w']*"
        for hit in re.finditer(pat, prose, re.I):
            phrase = " ".join(hit.group(0).lower().replace("-", " ").split())
            if phrase not in " ".join(low.replace("-", " ").split()):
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
    for a in m.announcements:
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


_REVIEW_SCHEMA = {
    "type": "object",
    "properties": {
        "problems": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "result": {"type": "integer", "description": "the result's number"},
                    "field": {"type": "string", "enum": ["outcome", *PROSE]},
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


def _norm(text: str) -> str:
    return " ".join((text or "").split()).lower()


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
        corpus = _norm(self._corpus)
        self._found = []
        for p in a.get("problems") or []:
            if not isinstance(p, dict):
                continue
            quote = _norm(str(p.get("quote") or "")).strip(" .\"'")
            if len(quote) < 12 or quote not in corpus:
                continue  # unquotable: the reviewer may be the one mistaken
            self._found.append(p)
        return ToolOutcome("Recorded.", done=True)

    def review(self, rep: WeeklyReport, m: Material) -> list[str]:
        self._corpus = m.corpus()
        cards = []
        for i, r in enumerate(rep.results(), 1):
            cards += [f"Result {i}. [{r['outcome']}] {r['headline']}",
                      f"  question: {r['question']}", f"  answer: {r['answer']}",
                      f"  why: {r['why']}", f"  idea: {r['idea']}",
                      f"  rests on: {', '.join(r['declarations'])}", ""]
        prompt = ("### The report's results\n\n" + "\n".join(cards)
                  + "\n\n### The material\n\n" + self._corpus)
        self._found = []
        self.run(prompt, max_turns=3)
        results = rep.results()
        out = []
        for p in self._found:
            k = p.get("result")
            head = results[k - 1]["headline"][:60] if isinstance(k, int) and 0 < k <= len(results) else "?"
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
        rep.outlook = [_s(x) for x in a.get("outlook") or [] if _s(x)]
        mine = [{"term": _s(g.get("term")), "meaning": _s(g.get("meaning"))}
                for g in a.get("glossary") or [] if isinstance(g, dict) and g.get("term")]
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
        if rep.rounds >= max(1, self.cfg.weekly_max_rounds):
            return ToolOutcome("Recorded with unresolved issues.", done=True, result=rep)
        return ToolOutcome(
            "Refused -- the report failed these checks:\n"
            + "\n".join(f"- {x}" for x in rep.issues)
            + "\n\nFix all of them and call `submit_weekly_report` again with the "
            "whole report.",
            is_error=True,
        )

    def write(self, m: Material) -> WeeklyReport:
        rep = WeeklyReport(
            week=m.week, start=m.start.isoformat(), end=m.end.isoformat(),
            partial=m.partial, period=m.period, language=self.language, model=self.spec.model,
            generated=dt.date.today().isoformat(), stats=m.stats(),
        )
        self._m, self._rep = m, rep
        run = self.run(render_material(m, self.language),
                       max_turns=self.cfg.weekly_max_rounds + 2)
        if not run.ok and not rep.fields:
            rep.issues = [f"no report was submitted ({run.reason})"]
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
            "minutes": rep.minutes(), "outcomes": OUTCOMES}
    path.write_text(json.dumps(page, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    news = root / NEWS_PATH
    data = json.loads(news.read_text(encoding="utf-8"))
    p = rep.kind
    data["entries"] = [e for e in data["entries"]
                       if not (e.get("kind") == p.adjective and e.get(p.news_key) == rep.week)]
    data["entries"].insert(0, rep.news_entry(today))
    news.write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    return [path, news]
