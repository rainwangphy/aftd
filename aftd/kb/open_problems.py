"""The open-problem list: questions the literature leaves open, and where they stand.

Why a list, and not just nodes
------------------------------
A knowledge-base node is a Lean declaration. Most open problems are not one yet:
they are a sentence in a paper's conclusion ("we do not know whether ...", a
numbered conjecture) that nobody has formalized. Turning that sentence into a
faithful Lean statement is real work, and it is the Proposer's work. The list
holds the problems *before* that step, so that the reading (the scout, daily) and
the formalizing (the Proposer, whenever its topic comes round) are decoupled.

Each entry records where it came from and how we know it is open:

  origin = stated    the paper itself poses it (a conjecture, an open question);
                     `quote` is a verbatim excerpt and is checked against the text
  origin = proposed  the scout raises it from what the paper proves -- the
                     natural next question the paper does not settle; it has no
                     quote, so `rationale` has to say why it is open and worth it

Status is partly stored and partly derived. Stored: `open`, `reported_solved`
(a later paper claims to settle it -- a claim, not a check), `dropped`. Derived
from the knowledge base through `links`: an entry with a linked node is
*formalized*, and one whose `statement` or `negation` node is proved in Lean is
*settled in Lean*. Nothing else is ever called solved here.

The scout also records every paper it has looked at, so a paper is read once no
matter how many feeds or days it shows up in.

Who states an entry
-------------------
One queue, two hands, one rule. Claude Code's stating pass (daily, step 2)
picks first, from the gaps file; it marks the pass's start and end
(`aftd problems stating start|done`). The agents' Proposer -- the daemon's
formalize lane -- waits while the pass runs, and then takes only what the
pass has seen and left: entries found before the pass started
(`StatingPass.cutoff`). Both write the same links (statement, negation,
partial, definition) through the same checks; a node's `origin` says whose
it is.
"""

from __future__ import annotations

import json
import re
import sqlite3
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Sequence

SCHEMA = """
CREATE TABLE IF NOT EXISTS open_problems (
    id           INTEGER PRIMARY KEY AUTOINCREMENT,
    title        TEXT NOT NULL,
    statement    TEXT NOT NULL,              -- the precise question, in words
    origin       TEXT NOT NULL,              -- stated | proposed
    source       TEXT NOT NULL DEFAULT '',   -- e.g. arXiv:2610.01234
    source_title TEXT NOT NULL DEFAULT '',
    location     TEXT NOT NULL DEFAULT '',   -- e.g. "Conjecture 5.2 (Sec. 6)"
    quote        TEXT NOT NULL DEFAULT '',   -- verbatim, for origin = stated
    rationale    TEXT NOT NULL DEFAULT '',
    topic        TEXT NOT NULL DEFAULT '',
    tractability INTEGER NOT NULL DEFAULT 3, -- 1 (hopeless) .. 5 (a day's work)
    interest     INTEGER NOT NULL DEFAULT 3, -- 1 (curiosity) .. 5 (landmark)
    formalization TEXT NOT NULL DEFAULT '',  -- how it would be stated in Lean
    status       TEXT NOT NULL DEFAULT 'open',
    status_note  TEXT NOT NULL DEFAULT '',
    links        TEXT NOT NULL DEFAULT '[]', -- [{"node": name, "role": ...}]
    found_by     TEXT NOT NULL DEFAULT '',
    found_at     REAL NOT NULL,
    updated_at   REAL NOT NULL,
    meta         TEXT NOT NULL DEFAULT '{}'
);

CREATE TABLE IF NOT EXISTS scouted_papers (
    arxiv_id    TEXT PRIMARY KEY,            -- without version
    title       TEXT NOT NULL DEFAULT '',
    authors     TEXT NOT NULL DEFAULT '',
    categories  TEXT NOT NULL DEFAULT '',
    published   TEXT NOT NULL DEFAULT '',
    comment     TEXT NOT NULL DEFAULT '',
    via         TEXT NOT NULL DEFAULT '',    -- which feed found it
    verdict     TEXT NOT NULL DEFAULT '',    -- skipped | screened_out | read | error
    n_problems  INTEGER NOT NULL DEFAULT 0,
    note        TEXT NOT NULL DEFAULT '',
    scanned_at  REAL NOT NULL
);

CREATE INDEX IF NOT EXISTS open_problems_topic ON open_problems(topic);
CREATE INDEX IF NOT EXISTS open_problems_source ON open_problems(source);
"""

ORIGINS = ("stated", "proposed")
STORED_STATUSES = ("open", "reported_solved", "dropped")
# How a knowledge-base node relates to a problem. Only proving a `statement` or
# a `negation` node settles it; a `partial` result is progress, not an answer;
# a `definition` is the quantity or notion the entry asks about.
LINK_ROLES = ("statement", "negation", "partial", "definition")
# What a link must be to settle its entry: a proposition, proved. A definition
# (even one linked as the `statement`) is "proved" the moment it is accepted,
# and says nothing about the answer.
SETTLING_KINDS = ("theorem", "lemma")


def normalize(text: str) -> str:
    """Lower-case, letters and digits only, single spaces.

    Used for duplicate titles and for checking a quote against the paper: HTML
    extraction mangles whitespace, ligatures and math, and a verbatim check that
    trips on those would refuse honest quotes.
    """
    text = text.replace("ﬁ", "fi").replace("ﬂ", "fl").replace("ﬀ", "ff")
    return re.sub(r"[^a-z0-9]+", " ", text.lower()).strip()


def quote_in(quote: str, text: str) -> bool:
    """Whether `quote` occurs in `text`, up to `normalize`.

    Short quotes are refused outright: "open problem" occurs in every paper the
    scout reads and proves nothing about which problem is meant.
    """
    q = normalize(quote)
    return len(q.split()) >= 6 and q in normalize(text)


@dataclass
class OpenProblem:
    id: int
    title: str
    statement: str
    origin: str
    source: str = ""
    source_title: str = ""
    location: str = ""
    quote: str = ""
    rationale: str = ""
    topic: str = ""
    tractability: int = 3
    interest: int = 3
    formalization: str = ""
    status: str = "open"
    status_note: str = ""
    links: list[dict[str, str]] = field(default_factory=list)
    found_by: str = ""
    found_at: float = 0.0
    updated_at: float = 0.0
    meta: dict[str, Any] = field(default_factory=dict)

    @classmethod
    def from_row(cls, row: sqlite3.Row) -> "OpenProblem":
        d = dict(row)
        d["links"] = json.loads(d["links"])
        d["meta"] = json.loads(d["meta"])
        return cls(**d)

    @property
    def ref(self) -> str:
        return f"OP-{self.id}"

    def cite(self) -> str:
        """Where the entry comes from, as prompts and reports should put it. A
        proposed entry's `location` is the result it builds on, not where the
        paper asks it: "arXiv:2610.15860, after Theorem 1" was read as the paper
        raising OP-203, and a stated node and a blog draft said so."""
        if self.origin != "proposed":
            return ", ".join(x for x in (self.source, self.location) if x)
        on = re.sub(r"^(after|following)\s+", "", self.location.strip(), flags=re.I)
        base = ", ".join(x for x in (self.source, on) if x)
        return f"proposed here, building on {base}; the paper does not ask it" if base \
            else "proposed here"

    def one_line(self) -> str:
        return (
            f"{self.ref} [{self.topic or '?'}] {self.title} "
            f"(t{self.tractability}/i{self.interest}, {self.source or self.found_by})"
        )


class OpenProblems:
    """The list, on the knowledge base's SQLite connection."""

    def __init__(self, store):
        self.store = store
        self.conn: sqlite3.Connection = store.conn
        self.conn.executescript(SCHEMA)
        self.conn.commit()

    # ---------------------------------------------------------------- entries
    def add(
        self,
        *,
        title: str,
        statement: str,
        origin: str,
        source: str = "",
        source_title: str = "",
        location: str = "",
        quote: str = "",
        rationale: str = "",
        topic: str = "",
        tractability: int = 3,
        interest: int = 3,
        formalization: str = "",
        found_by: str = "",
        meta: dict[str, Any] | None = None,
    ) -> OpenProblem:
        if origin not in ORIGINS:
            raise ValueError(f"origin must be one of {ORIGINS}, not {origin!r}")
        now = time.time()
        with self.store.tx() as c:
            cur = c.execute(
                "INSERT INTO open_problems (title,statement,origin,source,source_title,"
                "location,quote,rationale,topic,tractability,interest,formalization,"
                "status,found_by,found_at,updated_at,meta)"
                " VALUES (?,?,?,?,?,?,?,?,?,?,?,?,'open',?,?,?,?)",
                (
                    title.strip(),
                    statement.strip(),
                    origin,
                    source.strip(),
                    source_title.strip(),
                    location.strip(),
                    quote.strip(),
                    rationale.strip(),
                    topic.strip(),
                    _clamp(tractability),
                    _clamp(interest),
                    formalization.strip(),
                    found_by,
                    now,
                    now,
                    json.dumps(meta or {}),
                ),
            )
            pid = cur.lastrowid
        return self.get(pid)  # type: ignore[arg-type,return-value]

    def get(self, pid: int | str) -> OpenProblem | None:
        try:
            pid = int(str(pid).upper().removeprefix("OP-"))
        except ValueError:
            return None
        row = self.conn.execute(
            "SELECT * FROM open_problems WHERE id=?", (pid,)
        ).fetchone()
        return OpenProblem.from_row(row) if row else None

    def all(
        self,
        *,
        status: str | Sequence[str] | None = None,
        topic: str | None = None,
        topics: Sequence[str] | None = None,
        source: str | None = None,
    ) -> list[OpenProblem]:
        """Entries filtered by *effective* status (see `effective_status`)."""
        q, args = "SELECT * FROM open_problems WHERE 1=1", []
        if topic:
            q += " AND topic=?"
            args.append(topic)
        if topics:
            q += f" AND topic IN ({','.join('?' * len(topics))})"
            args += list(topics)
        if source:
            q += " AND source=?"
            args.append(source)
        q += " ORDER BY id"
        out = [OpenProblem.from_row(r) for r in self.conn.execute(q, args)]
        if status:
            want = {status} if isinstance(status, str) else set(status)
            out = [p for p in out if self.effective_status(p) in want]
        return out

    def search(self, query: str, limit: int = 20) -> list[OpenProblem]:
        """Entries sharing words with `query`, best overlap first."""
        words = set(normalize(query).split()) - _STOP
        if not words:
            return []
        scored = []
        for p in self.all():
            hay = set(normalize(f"{p.title} {p.statement} {p.source}").split())
            hit = len(words & hay)
            if hit:
                scored.append((-hit, p.id, p))
        scored.sort()
        return [p for _, _, p in scored[:limit]]

    def duplicate_of(self, *, title: str, source: str, location: str) -> OpenProblem | None:
        """An entry this one would repeat: same title, or same source and location."""
        nt = normalize(title)
        nl = normalize(location)
        for p in self.all():
            if nt and normalize(p.title) == nt:
                return p
            if source and p.source == source and nl and normalize(p.location) == nl:
                return p
        return None

    def set_status(self, pid: int, status: str, note: str = "") -> None:
        if status not in STORED_STATUSES:
            raise ValueError(f"status must be one of {STORED_STATUSES}")
        with self.store.tx() as c:
            c.execute(
                "UPDATE open_problems SET status=?, status_note=?, updated_at=?"
                " WHERE id=?",
                (status, note.strip(), time.time(), pid),
            )

    def link(self, pid: int, node: str, role: str = "statement") -> None:
        """Record that knowledge-base node `node` formalizes (part of) problem `pid`."""
        if role not in LINK_ROLES:
            raise ValueError(f"role must be one of {LINK_ROLES}")
        p = self.get(pid)
        if p is None:
            raise ValueError(f"no open problem {pid}")
        links = [l for l in p.links if l.get("node") != node]
        links.append({"node": node, "role": role})
        with self.store.tx() as c:
            c.execute(
                "UPDATE open_problems SET links=?, updated_at=? WHERE id=?",
                (json.dumps(links), time.time(), pid),
            )

    def update_meta(self, pid: int, **fields: Any) -> None:
        p = self.get(pid)
        if p is None:
            raise ValueError(f"no open problem {pid}")
        meta = {**p.meta, **fields}
        with self.store.tx() as c:
            c.execute(
                "UPDATE open_problems SET meta=?, updated_at=? WHERE id=?",
                (json.dumps(meta), time.time(), pid),
            )

    def formalize_targets(self, limit: int, max_tries: int = 2,
                          min_tractability: int = 1,
                          found_before: float | None = None) -> list[OpenProblem]:
        """Open entries no Lean statement covers yet, most promising first.

        An entry the Proposer has declared unformalizable, or tried `max_tries`
        times without a statement surviving, is left alone: it stays on the
        list for a human, but the daily run stops spending on it. So is one
        below `min_tractability`, and one found at or after `found_before`
        (Claude Code has not had its pick of it yet).
        """
        out = [
            p
            for p in self.all(status=["open", "formalized"])
            if (found_before is None or p.found_at < found_before)
            and not self.has_statement(p)
            and not p.meta.get("unformalizable")
            and int(p.meta.get("formalize_tries", 0)) < max_tries
            and p.tractability >= min_tractability
        ]
        out.sort(key=lambda p: (-(p.tractability * p.interest), -p.found_at))
        return out[:limit]

    def has_statement(self, p: OpenProblem) -> bool:
        """Whether a live node states the problem itself (or its refutation).

        Partial results alone do not count: an entry whose main statement did
        not survive the round trip is still waiting to be formalized.
        """
        for l in p.links:
            if l.get("role") not in ("statement", "negation"):
                continue
            n = self.store.by_name(l.get("node", ""))
            if n is not None and n.status not in ("rejected", "split"):
                return True
        return False

    def effective_status(self, p: OpenProblem) -> str:
        """The stored status, refined by what the knowledge base says.

        `settled_in_lean`: a linked `statement` or `negation` theorem is proved
        and its axioms are clean (a linked definition never settles it). `formalized`: a linked node exists and is not
        rejected. Otherwise the stored status stands.
        """
        if p.status == "dropped":
            return "dropped"
        live = False
        for l in p.links:
            n = self.store.by_name(l.get("node", ""))
            if n is None or n.status in ("rejected", "split"):
                continue
            live = True
            if (l.get("role") in ("statement", "negation") and n.status == "proved"
                    and n.kind in SETTLING_KINDS):
                return "settled_in_lean"
        if live:
            return "formalized"
        return p.status

    # ----------------------------------------------------------------- papers
    def seen(self, arxiv_id: str) -> bool:
        return (
            self.conn.execute(
                "SELECT 1 FROM scouted_papers WHERE arxiv_id=?", (arxiv_id,)
            ).fetchone()
            is not None
        )

    def record_paper(
        self,
        arxiv_id: str,
        *,
        verdict: str,
        title: str = "",
        authors: str = "",
        categories: str = "",
        published: str = "",
        comment: str = "",
        via: str = "",
        n_problems: int = 0,
        note: str = "",
    ) -> None:
        with self.store.tx() as c:
            c.execute(
                "INSERT INTO scouted_papers (arxiv_id,title,authors,categories,"
                "published,comment,via,verdict,n_problems,note,scanned_at)"
                " VALUES (?,?,?,?,?,?,?,?,?,?,?)"
                " ON CONFLICT(arxiv_id) DO UPDATE SET verdict=excluded.verdict,"
                " n_problems=excluded.n_problems, note=excluded.note,"
                " scanned_at=excluded.scanned_at",
                (
                    arxiv_id,
                    title,
                    authors,
                    categories,
                    published,
                    comment,
                    via,
                    verdict,
                    n_problems,
                    note[:2000],
                    time.time(),
                ),
            )

    def papers(self, limit: int = 50) -> list[dict[str, Any]]:
        return [
            dict(r)
            for r in self.conn.execute(
                "SELECT * FROM scouted_papers ORDER BY scanned_at DESC LIMIT ?",
                (limit,),
            )
        ]

    # ----------------------------------------------------------------- output
    def markdown(self) -> str:
        """The whole list as a Markdown document, open problems first."""
        order = ["open", "formalized", "reported_solved", "settled_in_lean", "dropped"]
        heads = {
            "open": "Open",
            "formalized": "Formalized (a Lean statement exists, not yet settled)",
            "reported_solved": "Reported solved in the literature (not checked here)",
            "settled_in_lean": "Settled in Lean",
            "dropped": "Dropped",
        }
        groups: dict[str, list[OpenProblem]] = {k: [] for k in order}
        for p in self.all():
            groups.setdefault(self.effective_status(p), []).append(p)
        n_papers = self.conn.execute("SELECT COUNT(*) FROM scouted_papers").fetchone()[0]
        n_read = self.conn.execute(
            "SELECT COUNT(*) FROM scouted_papers WHERE verdict LIKE 'read%'"
        ).fetchone()[0]
        lines = [
            "# Open problems",
            "",
            f"Generated {time.strftime('%Y-%m-%d %H:%M')} from the knowledge base "
            f"(`aftd problems export`). {sum(len(v) for v in groups.values())} "
            f"entries; the scout has screened {n_papers} papers and read {n_read} "
            f"in full.",
            "",
            "*stated*: the source poses it (the quote is checked against the text). "
            "*proposed*: raised by the scout from what the source proves. Only a "
            "Lean proof settles an entry here.",
        ]
        for status in order:
            items = groups.get(status) or []
            if not items:
                continue
            lines += ["", f"## {heads[status]} ({len(items)})"]
            items.sort(key=lambda p: (p.topic, -(p.tractability * p.interest), p.id))
            for p in items:
                lines += ["", f"### {p.ref} · {p.title}", ""]
                lines.append(
                    f"- **topic** {p.topic or '?'} · **origin** {p.origin} · "
                    f"**tractability** {p.tractability}/5 · **interest** {p.interest}/5"
                )
                src = p.cite()
                if src:
                    title = f" — *{p.source_title}*" if p.source_title else ""
                    lines.append(f"- **source** {src}{title}")
                lines += ["", p.statement]
                if p.quote:
                    lines += ["", "> " + p.quote.replace("\n", " ")]
                if p.rationale:
                    lines += ["", f"*Why:* {p.rationale}"]
                if p.formalization:
                    lines += ["", f"*In Lean:* {p.formalization}"]
                if p.links:
                    lines += [
                        "",
                        "*Nodes:* "
                        + ", ".join(f"`{l['node']}` ({l['role']})" for l in p.links),
                    ]
                if p.status_note:
                    lines += ["", f"*Note:* {p.status_note}"]
        return "\n".join(lines) + "\n"


_STOP = set(
    "a an the of for and or in on to is are be with by under we that this it as "
    "at from any every all there exists whether does do not".split()
)


def _clamp(x: Any) -> int:
    try:
        return max(1, min(5, int(round(float(x)))))
    except (TypeError, ValueError):
        return 3


class StatingPass:
    """Claude Code's stating pass, as the formalize lane sees it: running or
    not, and which entries it has had its pick of. Kept in a small JSON file
    (state/stating.json): {"start": t, "done": t}."""

    HOURS = 3.5  # the pass's three hours, and some slack if `done` is never marked
    STALE_HOURS = 36.0  # no pass for this long: Claude Code is not running

    def __init__(self, path: Path):
        self.path = Path(path)

    def _read(self) -> dict:
        try:
            return json.loads(self.path.read_text())
        except (OSError, ValueError):
            return {}

    def mark(self, what: str, now: float | None = None) -> None:
        now = time.time() if now is None else now
        d = {"start": now} if what == "start" else {**self._read(), "done": now}
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(json.dumps(d))
        tmp.replace(self.path)

    def running(self, now: float | None = None) -> bool:
        now = time.time() if now is None else now
        d = self._read()
        start, done = d.get("start"), d.get("done")
        return bool(start) and not (done and done >= start) and now - start < self.HOURS * 3600

    def cutoff(self, now: float | None = None) -> float:
        """Entries found before this have been on a finished pass's list. Without
        any pass on record, or none for STALE_HOURS, there is no one to wait for."""
        now = time.time() if now is None else now
        start = self._read().get("start")
        if not start or now - start > self.STALE_HOURS * 3600:
            return now
        return start

