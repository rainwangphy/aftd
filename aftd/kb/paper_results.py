"""Results the papers prove: theorems worth formalizing, and where they stand.

The open-problem list (`open_problems.py`) holds what the literature leaves
open. Most of what a day's papers contain is the other thing: theorems they
prove, with their proofs. Formalizing one is a smaller job than an open
problem -- the proof is there to follow -- and gives later work something to
build on. The scout records the ones worth it here, with the paper's own
statement (`quote`, checked against the text), where it is (`location`), a
precise statement, and a sketch of the proof; the stating pass turns them into
Lean with `provenance: "literature"`, and the prover follows the sketch.

These are not open problems and are kept apart from that list: the site's
open-problems page never shows them. Status is stored (`open`, `dropped`)
and refined by the knowledge base through `node`: `stated` once a node states
the result, `proved` once Lean has proved it.
"""

from __future__ import annotations

import json
import sqlite3
import time
from dataclasses import dataclass, field
from typing import Any, Sequence

from .open_problems import _clamp, normalize

SCHEMA = """
CREATE TABLE IF NOT EXISTS paper_results (
    id           INTEGER PRIMARY KEY AUTOINCREMENT,
    title        TEXT NOT NULL,
    statement    TEXT NOT NULL,              -- the precise claim, in words
    source       TEXT NOT NULL DEFAULT '',   -- e.g. arXiv:2610.01234
    source_title TEXT NOT NULL DEFAULT '',
    location     TEXT NOT NULL DEFAULT '',   -- e.g. "Theorem 3.2"
    quote        TEXT NOT NULL DEFAULT '',   -- verbatim, from the paper's statement
    proof_sketch TEXT NOT NULL DEFAULT '',   -- the paper's argument, for the prover
    topic        TEXT NOT NULL DEFAULT '',
    tractability INTEGER NOT NULL DEFAULT 3, -- 1 (a large library away) .. 5 (a day's work)
    interest     INTEGER NOT NULL DEFAULT 3, -- 1 (curiosity) .. 5 (the paper's main result)
    formalization TEXT NOT NULL DEFAULT '',  -- how it would be stated in Lean
    status       TEXT NOT NULL DEFAULT 'open',
    status_note  TEXT NOT NULL DEFAULT '',
    node         TEXT NOT NULL DEFAULT '',   -- the knowledge-base node that states it
    found_by     TEXT NOT NULL DEFAULT '',
    found_at     REAL NOT NULL,
    updated_at   REAL NOT NULL,
    meta         TEXT NOT NULL DEFAULT '{}'
);
CREATE INDEX IF NOT EXISTS paper_results_source ON paper_results(source);
"""

STORED_STATUSES = ("open", "dropped")


@dataclass
class PaperResult:
    id: int
    title: str
    statement: str
    source: str = ""
    source_title: str = ""
    location: str = ""
    quote: str = ""
    proof_sketch: str = ""
    topic: str = ""
    tractability: int = 3
    interest: int = 3
    formalization: str = ""
    status: str = "open"
    status_note: str = ""
    node: str = ""
    found_by: str = ""
    found_at: float = 0.0
    updated_at: float = 0.0
    meta: dict[str, Any] = field(default_factory=dict)

    @classmethod
    def from_row(cls, row: sqlite3.Row) -> "PaperResult":
        d = dict(row)
        d["meta"] = json.loads(d["meta"])
        return cls(**d)

    @property
    def ref(self) -> str:
        return f"PR-{self.id}"

    def one_line(self) -> str:
        return (f"{self.ref} [{self.topic or '?'}] {self.title} -- {self.source} {self.location}"
                f" (t{self.tractability}/i{self.interest})")


class PaperResults:
    """The list, on the knowledge base's SQLite connection."""

    def __init__(self, store):
        self.store = store
        self.conn: sqlite3.Connection = store.conn
        self.conn.executescript(SCHEMA)
        self.conn.commit()

    def add(self, *, title: str, statement: str, source: str = "", source_title: str = "",
            location: str = "", quote: str = "", proof_sketch: str = "", topic: str = "",
            tractability: int = 3, interest: int = 3, formalization: str = "",
            found_by: str = "", meta: dict[str, Any] | None = None) -> PaperResult:
        now = time.time()
        with self.store.tx() as c:
            cur = c.execute(
                "INSERT INTO paper_results (title,statement,source,source_title,location,quote,"
                "proof_sketch,topic,tractability,interest,formalization,status,found_by,"
                "found_at,updated_at,meta) VALUES (?,?,?,?,?,?,?,?,?,?,?,'open',?,?,?,?)",
                (title.strip(), statement.strip(), source.strip(), source_title.strip(),
                 location.strip(), quote.strip(), proof_sketch.strip(), topic.strip(),
                 _clamp(tractability), _clamp(interest), formalization.strip(), found_by,
                 now, now, json.dumps(meta or {})),
            )
            rid = cur.lastrowid
        return self.get(rid)  # type: ignore[arg-type,return-value]

    def get(self, rid: int | str) -> PaperResult | None:
        try:
            rid = int(str(rid).upper().removeprefix("PR-"))
        except ValueError:
            return None
        row = self.conn.execute("SELECT * FROM paper_results WHERE id=?", (rid,)).fetchone()
        return PaperResult.from_row(row) if row else None

    def all(self, *, status: str | Sequence[str] | None = None,
            source: str | None = None) -> list[PaperResult]:
        """Entries filtered by *effective* status (see `effective_status`)."""
        q, args = "SELECT * FROM paper_results WHERE 1=1", []
        if source:
            q += " AND source=?"
            args.append(source)
        out = [PaperResult.from_row(r) for r in self.conn.execute(q + " ORDER BY id", args)]
        if status:
            want = {status} if isinstance(status, str) else set(status)
            out = [r for r in out if self.effective_status(r) in want]
        return out

    def duplicate_of(self, *, title: str, source: str, location: str) -> PaperResult | None:
        """An entry this one would repeat: same title, or same source and location."""
        nt, nl = normalize(title), normalize(location)
        for r in self.all():
            if nt and normalize(r.title) == nt:
                return r
            if source and r.source == source and nl and normalize(r.location) == nl:
                return r
        return None

    def set_status(self, rid: int, status: str, note: str = "") -> None:
        if status not in STORED_STATUSES:
            raise ValueError(f"status must be one of {STORED_STATUSES}")
        with self.store.tx() as c:
            c.execute("UPDATE paper_results SET status=?, status_note=?, updated_at=? WHERE id=?",
                      (status, note.strip(), time.time(), rid))

    def link(self, rid: int, node: str) -> None:
        """Record that knowledge-base node `node` states result `rid`."""
        if self.get(rid) is None:
            raise ValueError(f"no paper result {rid}")
        with self.store.tx() as c:
            c.execute("UPDATE paper_results SET node=?, updated_at=? WHERE id=?",
                      (node, time.time(), rid))

    def effective_status(self, r: PaperResult) -> str:
        """`proved` or `stated` from the linked node, if it is live; else the stored status."""
        if r.status == "dropped":
            return "dropped"
        n = self.store.by_name(r.node) if r.node else None
        if n is not None and n.status not in ("rejected", "split"):
            return "proved" if n.status == "proved" else "stated"
        return r.status

    def update_meta(self, rid: int, **fields: Any) -> None:
        r = self.get(rid)
        if r is None:
            raise ValueError(f"no paper result {rid}")
        with self.store.tx() as c:
            c.execute("UPDATE paper_results SET meta=?, updated_at=? WHERE id=?",
                      (json.dumps({**r.meta, **fields}), time.time(), rid))

    def targets(self, limit: int | None = None, *, max_tries: int | None = None,
                found_before: float | None = None) -> list[PaperResult]:
        """Results no node states yet, most promising first: tractable and central.
        For the formalize lane: not one tried `max_tries` times, declared
        unformalizable, or found at or after `found_before` (Claude Code has not
        had its pick of it yet)."""
        out = self.all(status="open")
        if max_tries is not None:
            out = [r for r in out if int(r.meta.get("formalize_tries", 0)) < max_tries
                   and not r.meta.get("unformalizable")]
        if found_before is not None:
            out = [r for r in out if r.found_at < found_before]
        out.sort(key=lambda r: (-(r.tractability * r.interest), -r.found_at))
        return out[:limit] if limit else out
