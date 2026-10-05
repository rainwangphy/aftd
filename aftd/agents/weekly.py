"""The interpreter's weekly report: what Lean accepted this week, in words.

    aftd interpret --week                 # the week that contains yesterday
    aftd interpret --week 2026-W40 --write

The per-proof explanation tells a reader how one argument goes. A reader who
comes back once a week needs the other view: which questions were settled,
which papers they came from, what is still open. That is this report. It is
written by the interpreter's model and kept to the interpreter's standard:

*Built from what Lean accepted.* The material is assembled by code, not
recalled by the model: every theorem whose first `node_proved` event falls in
the week (and whose axioms are trusted), the announcements published that
week, the statements posed that week and still unproved. The numbers printed
with the report are computed here, never written by the model.

*Checked mechanically before it is kept.* The report comes back structured --
a lede, sections that each name the theorems they report, an outlook -- and the
terminal tool, `submit_weekly_report`, refuses one that names a declaration
Lean did not accept this week, cites an arXiv number that is not in the
material, leaves a published announcement uncovered, or names an author of a
paper it cites. A refused report goes back with the reasons, at most
`interpreter_max_rounds` times; one still failing is kept with its issues
listed, and `--write` will not publish it.

Reports live in `platform/web/weekly/<week>.json`; the site builds a page for
each and the News section links to it. `aftd daily` writes the previous week's
report on `weekly_weekday` (Monday by default).
"""

from __future__ import annotations

import datetime as dt
import json
import re
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from ..config import TRUSTED_AXIOMS, Config
from ..kb import Node, Store
from .base import Agent, Tool, ToolOutcome
from .interpreter import Interpretation, interpreter_spec
from .prompts import WEEKLY_SYSTEM

NEWS_PATH = Path("platform") / "web" / "news.json"
WEEKLY_DIR = Path("platform") / "web" / "weekly"

MAX_SECTIONS = 10
MAX_PER_GROUP = 40  # theorems listed per source in the prompt
# Backticked names in one section's prose. The full list is printed under the
# section anyway; prose that names every helper lemma is unreadable.
MAX_NAMED_IN_BODY = 4
_WEEK = re.compile(r"^(\d{4})-W(\d{2})$")
_TICKED = re.compile(r"`([^`\n]+)`")
_ARXIV = re.compile(r"(?<![\d.])(\d{4}\.\d{4,5})(?:v\d+)?(?![\d])")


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


def _span(start: dt.date, end: dt.date) -> str:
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


@dataclass
class Material:
    """Everything the report may draw on, assembled by code."""

    week: str
    start: dt.date  # Monday
    end: dt.date  # Sunday
    partial: bool  # the week is not over yet
    theorems: list[Theorem] = field(default_factory=list)
    announcements: list[dict] = field(default_factory=list)  # News, kind proof
    context: list[dict] = field(default_factory=list)  # News, other kinds
    open: list[str] = field(default_factory=list)  # English of unproved statements
    papers: list[tuple[str, str]] = field(default_factory=list)  # read this week
    titles: dict[str, str] = field(default_factory=dict)  # arXiv id -> title
    topic_titles: dict[str, str] = field(default_factory=dict)
    authors: set[str] = field(default_factory=set)  # full names, never to be printed

    def names(self) -> set[str]:
        return {t.name for t in self.theorems}

    def arxiv_ids(self) -> set[str]:
        ids = set(self.titles)
        for t in self.theorems:
            ids |= _arxiv(t.source) | _arxiv(t.informal)
        for a in self.announcements + self.context:
            ids |= _arxiv(a.get("body", "")) | _arxiv(json.dumps(a.get("links") or []))
        return ids | {a for a, _ in self.papers}

    def stats(self) -> dict[str, int]:
        return {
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
) -> Material:
    from ..kb import OpenProblems

    now = now or dt.datetime.now()
    sunday = monday + dt.timedelta(days=6)
    t0 = dt.datetime.combine(monday, dt.time()).timestamp()
    t1 = dt.datetime.combine(sunday + dt.timedelta(days=1), dt.time()).timestamp()
    m = Material(
        week=week_label(monday), start=monday, end=sunday,
        partial=now.timestamp() < t1,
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
        ))

    m.open = [
        n.informal for n in store.nodes()
        if n.kind == "theorem" and t0 <= n.created_at < t1
        and n.status not in ("proved", "rejected", "split") and n.informal.strip()
    ]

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
    parts = [
        f"Write the weekly report for {m.week} ({_span(m.start, m.end)}). "
        f"Write in {language}.",
        "",
        "### The week's numbers (computed; printed with the report)",
        f"- theorems Lean accepted: {st['theorems']}",
        f"- papers they come from: {st['sources']}; topics: {st['topics']}",
        f"- announcements published: {st['announcements']}",
        f"- statements posed this week and still unproved: {st['open']}",
        f"- new papers read: {st['papers_read']}",
    ]
    if m.partial:
        parts.append("- the week is not over: this is the report so far")
    parts += ["", "### Announcements published this week (cover every one)"]
    if not m.announcements:
        parts.append("(none)")
    for i, a in enumerate(m.announcements, 1):
        parts += [
            "",
            f"#### A{i}. {a.get('title', '')} ({a.get('date', '')})",
            a.get("body", "").strip(),
            "Declarations: " + ", ".join(f"`{x}`" for x in a.get("declarations") or []),
        ]
    if m.context:
        parts += ["", "### Other notes from this week's News (context only)"]
        parts += [f"- {e.get('date')}: {e.get('title')}" for e in m.context]
    parts += ["", "### Every theorem Lean accepted this week, by source"]
    for key, ts in m.groups():
        parts += ["", f"#### {key} ({len(ts)} theorem(s))"]
        for t in ts[:MAX_PER_GROUP]:
            line = f"- `{t.name}` [{t.topic}]: {_clip(t.informal, 240) or '(no English)'}"
            if t.sketch:
                line += f"\n  Proof idea: {_clip(t.sketch, 280)}"
            parts.append(line)
        if len(ts) > MAX_PER_GROUP:
            parts.append(f"- … and {len(ts) - MAX_PER_GROUP} more of the same kind")
    parts += ["", "### Statements posed this week that Lean has NOT accepted (open)"]
    parts += [f"- {_clip(x, 200)}" for x in m.open[:30]] or ["(none)"]
    if len(m.open) > 30:
        parts.append(f"- … and {len(m.open) - 30} more")
    return "\n".join(parts)


# ----------------------------------------------------------------- report
_STR = {"type": "string"}
_SCHEMA = {
    "type": "object",
    "properties": {
        "title": {**_STR, "description": "one line naming the week's main results"},
        "lede": {**_STR, "description": "two to four sentences: the main outcomes"},
        "sections": {
            "type": "array",
            "description": f"one per story, most significant first, at most {MAX_SECTIONS}",
            "items": {
                "type": "object",
                "properties": {
                    "heading": {**_STR, "description": "what was settled, briefly"},
                    "body": {
                        **_STR,
                        "description": "the question, what is now known, the idea of "
                        "the argument; plain text, blank line between paragraphs",
                    },
                    "declarations": {
                        "type": "array",
                        "items": _STR,
                        "description": "exact names of the theorems this section reports",
                    },
                },
                "required": ["heading", "body", "declarations"],
            },
        },
        "outlook": {**_STR, "description": "what remains open, two to four sentences"},
    },
    "required": ["title", "lede", "sections", "outlook"],
}


@dataclass
class WeeklyReport:
    week: str
    start: str
    end: str
    partial: bool = False
    language: str = "English"
    model: str = ""
    generated: str = ""
    title: str = ""
    lede: str = ""
    sections: list[dict[str, Any]] = field(default_factory=list)
    outlook: str = ""
    stats: dict[str, int] = field(default_factory=dict)
    issues: list[str] = field(default_factory=list)
    rounds: int = 0

    @property
    def ok(self) -> bool:
        return bool(self.title) and bool(self.sections) and not self.issues

    def to_json(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_json(cls, d: dict[str, Any]) -> "WeeklyReport":
        return cls(**{k: v for k, v in d.items() if k in cls.__dataclass_fields__})

    def declarations(self) -> list[str]:
        return list(dict.fromkeys(x for s in self.sections for x in s["declarations"]))

    def span(self) -> str:
        return _span(dt.date.fromisoformat(self.start), dt.date.fromisoformat(self.end))

    def numbers(self) -> str:
        s = self.stats
        o = s.get("open", 0)
        out = (
            f"Lean accepted {_n(s.get('theorems', 0), 'new theorem')} this week"
            + (" so far" if self.partial else "")
            + f", drawn from {_n(s.get('sources', 0), 'paper')} and "
            f"{_n(s.get('topics', 0), 'topic')}; {_n(o, 'statement')} posed this week "
            f"{'is' if o == 1 else 'are'} not yet proved."
        )
        if s.get("papers_read"):
            out += f" The reading covered {_n(s['papers_read'], 'new paper')}."
        return out

    def disclaimer(self) -> str:
        who = f" ({self.model})" if self.model else ""
        return (
            f"Written by a model{who} from the week's Lean-verified results. Every "
            f"declaration named here was checked by Lean; this summary is a reading "
            f"aid and is not itself machine-checked."
        )

    def to_markdown(self) -> str:
        out = [f"# {self.title}", "", f"*Weekly report {self.week}, {self.span()}*", "",
               self.lede.strip(), "", self.numbers(), ""]
        for s in self.sections:
            out += [f"## {s['heading']}", "", s["body"].strip(), ""]
            if s["declarations"]:
                out += ["Verified in Lean: " + ", ".join(f"`{x}`" for x in s["declarations"]), ""]
        if self.outlook.strip():
            out += ["## Still open", "", self.outlook.strip(), ""]
        if self.issues:
            out += ["## Unresolved checks", ""] + [f"- {x}" for x in self.issues] + [""]
        out += [f"*{self.disclaimer()}*", ""]
        return "\n".join(out)

    def news_entry(self, today: dt.date | None = None) -> dict[str, Any]:
        """The News item that points at the report's page. Dated the day after
        the week ends (when a Monday run publishes it), or today if earlier."""
        today = today or dt.date.today()
        date = min(dt.date.fromisoformat(self.end) + dt.timedelta(days=1), today)
        return {
            "date": date.isoformat(),
            "kind": "weekly",
            "week": self.week,
            "title": f"Week of {self.span()}: {self.title}",
            "body": self.lede.strip() + "\n\n" + self.numbers(),
            "declarations": [],
            "links": [{"label": "Read the weekly report", "href": f"weekly/{self.week}/"}],
        }


def check_report(rep: WeeklyReport, m: Material) -> list[str]:
    """Everything about a report that can be checked without a model."""
    issues: list[str] = []
    allowed = m.names()
    if not rep.title.strip():
        issues.append("the title is empty")
    if not rep.lede.strip():
        issues.append("the lede is empty")
    if not rep.sections:
        issues.append("there are no sections")
    if len(rep.sections) > MAX_SECTIONS:
        issues.append(f"{len(rep.sections)} sections: at most {MAX_SECTIONS}")
    for i, s in enumerate(rep.sections, 1):
        where = f"section {i} ({s['heading'][:60]!r})"
        if not s["heading"].strip() or not s["body"].strip():
            issues.append(f"{where} needs a heading and a body")
        if not s["declarations"]:
            issues.append(f"{where} names no theorem: list the declarations it reports")
        bad = [x for x in s["declarations"] if x not in allowed]
        if bad:
            issues.append(f"{where} lists declarations that are not among this week's "
                          f"theorems: {', '.join(bad[:8])}")
        named = set(_TICKED.findall(s["body"]))
        if len(named) > MAX_NAMED_IN_BODY:
            issues.append(f"{where} names {len(named)} theorems in its prose: name at most "
                          f"{MAX_NAMED_IN_BODY}, the ones that carry the result; the rest "
                          f"belong only in `declarations`")
        if "**" in s["body"] or re.search(r"^\s*#", s["body"], re.M):
            issues.append(f"{where}: the body must be plain text (no Markdown)")
    text = "\n".join([rep.title, rep.lede, rep.outlook]
                     + [s["heading"] + "\n" + s["body"] for s in rep.sections])
    stray = sorted({x for x in _TICKED.findall(text) if x.strip() not in allowed})
    if stray:
        issues.append(
            "backticks are only for this week's theorem names, and these are not "
            "among them: " + ", ".join(stray[:8])
            + ". Describe open statements in words, and write mathematics without backticks."
        )
    unknown = sorted(_arxiv(text) - m.arxiv_ids())
    if unknown:
        issues.append("arXiv numbers that are not in the material: " + ", ".join(unknown))
    covered = set(rep.declarations())
    for a in m.announcements:
        decls = [x for x in a.get("declarations") or [] if x in allowed]
        if decls and not covered & set(decls):
            issues.append(f"the announcement {a.get('title', '')[:80]!r} is not covered: "
                          f"add a section reporting e.g. {', '.join(decls[:3])}")
    if re.search(r"\bet al\b", text, re.I):
        issues.append('"et al." names authors: cite the paper by arXiv number instead')
    named = sorted(a for a in m.authors if a in text)
    if named:
        issues.append("names researchers (" + ", ".join(named[:5]) + "): cite papers "
                      "by arXiv number and title, never by author")
    return issues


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
        return WEEKLY_SYSTEM

    def tools(self) -> list[Tool]:
        return [Tool(
            "submit_weekly_report",
            "Submit the weekly report. It is checked mechanically before it is "
            "accepted: every declaration and backticked name must be one of this "
            "week's theorems, every arXiv number must come from the material, every "
            "published announcement must be covered, and no researcher may be "
            "named. A refused report comes back with the reasons; fix them and "
            "submit again.",
            _SCHEMA,
            self._submit,
        )]

    def _submit(self, a: dict) -> ToolOutcome:
        rep, m = self._rep, self._m
        assert rep is not None and m is not None, "submit_weekly_report outside write()"
        rep.rounds += 1
        rep.title = " ".join(str(a.get("title") or "").split())
        rep.lede = str(a.get("lede") or "").strip()
        rep.outlook = str(a.get("outlook") or "").strip()
        rep.sections = [
            {
                "heading": " ".join(str(s.get("heading") or "").split()),
                "body": str(s.get("body") or "").strip(),
                "declarations": list(dict.fromkeys(
                    str(x).strip().strip("`") for x in (s.get("declarations") or []) if x
                )),
            }
            for s in (a.get("sections") or []) if isinstance(s, dict)
        ]
        rep.issues = check_report(rep, m)
        if not rep.issues:
            return ToolOutcome("Accepted.", done=True, result=rep)
        self.log(f"weekly: submission {rep.rounds} failed {len(rep.issues)} check(s)")
        if rep.rounds >= max(1, self.cfg.interpreter_max_rounds):
            return ToolOutcome("Recorded with unresolved issues.", done=True, result=rep)
        return ToolOutcome(
            "Refused -- the report failed these mechanical checks:\n"
            + "\n".join(f"- {x}" for x in rep.issues)
            + "\n\nFix them and call `submit_weekly_report` again.",
            is_error=True,
        )

    def write(self, m: Material) -> WeeklyReport:
        rep = WeeklyReport(
            week=m.week, start=m.start.isoformat(), end=m.end.isoformat(),
            partial=m.partial, language=self.language, model=self.spec.model,
            generated=dt.date.today().isoformat(), stats=m.stats(),
        )
        self._m, self._rep = m, rep
        run = self.run(render_material(m, self.language),
                       max_turns=self.cfg.interpreter_max_turns)
        if not run.ok and not rep.sections:
            rep.issues = [f"no report was submitted ({run.reason})"]
        return rep


# ---------------------------------------------------------------- storage
def load_news(root: Path) -> list[dict]:
    path = root / NEWS_PATH
    return json.loads(path.read_text(encoding="utf-8"))["entries"] if path.is_file() else []


def report_path(root: Path, week: str) -> Path:
    return root / WEEKLY_DIR / f"{week}.json"


def save(root: Path, rep: WeeklyReport, *, today: dt.date | None = None) -> list[Path]:
    """Write the report where the site reads it and put its News item in
    place of any earlier one for the same week. Returns the files written."""
    if not rep.ok:
        raise ValueError("refusing to publish a report that failed its checks: "
                         + "; ".join(rep.issues))
    path = report_path(root, rep.week)
    path.parent.mkdir(parents=True, exist_ok=True)
    # The site is built without this package, so the sentences it prints are
    # stored alongside the report rather than recomputed there.
    page = {**rep.to_json(), "numbers": rep.numbers(), "disclaimer": rep.disclaimer()}
    path.write_text(json.dumps(page, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    news = root / NEWS_PATH
    data = json.loads(news.read_text(encoding="utf-8"))
    data["entries"] = [e for e in data["entries"]
                       if not (e.get("kind") == "weekly" and e.get("week") == rep.week)]
    data["entries"].insert(0, rep.news_entry(today))
    news.write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    return [path, news]
