"""Questions the agents raised from the knowledge base, waiting for review.

The agents' Proposer thinks about what the knowledge base holds and pitches
research questions; the Referee scores them, and the ones it approves land
here, in English, with the pitch's axis, delta, evidence and review. They are
not open problems yet: each is an item of Claude Code's inbox (inbox.py),
which adopts or drops it (`aftd candidates`); what the Referee refuses never
gets here. A question it adopts becomes an entry of the open-problem
list -- stated in Lean by whoever picks it from the queue, like any other
entry. Without Claude Code in the loop (`claude_code: false`) the Referee's
approval is the review, and an approved question is adopted at once.

Nothing here is shown on the site.
"""

from __future__ import annotations

import json
import time
from dataclasses import dataclass, field
from typing import Any

from .open_problems import OpenProblem, OpenProblems

SCHEMA = """
CREATE TABLE IF NOT EXISTS question_candidates (
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    name        TEXT NOT NULL,
    topic       TEXT NOT NULL DEFAULT '',
    question    TEXT NOT NULL,              -- the question, in English, as pitched
    status      TEXT NOT NULL DEFAULT 'pending',  -- pending | adopted | listed | dropped
    note        TEXT NOT NULL DEFAULT '',   -- why dropped; or the list entry it became
    created_at  REAL NOT NULL,
    decided_at  REAL NOT NULL DEFAULT 0,
    meta        TEXT NOT NULL DEFAULT '{}'  -- axis, baseline, delta, evidence, review
);
"""


@dataclass
class Candidate:
    id: int
    name: str
    topic: str
    question: str
    status: str = "pending"
    note: str = ""
    created_at: float = 0.0
    decided_at: float = 0.0
    meta: dict[str, Any] = field(default_factory=dict)

    @property
    def ref(self) -> str:
        return f"QC-{self.id}"

    def one_line(self) -> str:
        score = (self.meta.get("review") or {}).get("score")
        return (f"{self.ref} [{self.topic}{f', referee {score}' if score is not None else ''}] "
                f"{self.name}: {' '.join(self.question.split())[:160]}")


class Candidates:
    @property
    def conn(self):  # the calling thread's connection (`Store.conn`)
        return self.store.conn

    def __init__(self, store):
        self.store = store
        self.conn.executescript(SCHEMA)
        self.conn.commit()

    def add(self, *, name: str, topic: str, question: str, meta: dict[str, Any]) -> Candidate:
        with self.store.tx() as c:
            cur = c.execute(
                "INSERT INTO question_candidates (name,topic,question,created_at,meta) "
                "VALUES (?,?,?,?,?)",
                (name.strip(), topic.strip(), question.strip(), time.time(), json.dumps(meta)))
            cid = cur.lastrowid
        return self.get(cid)  # type: ignore[return-value]

    def get(self, cid: int | str) -> Candidate | None:
        try:
            cid = int(str(cid).upper().removeprefix("QC-"))
        except ValueError:
            return None
        row = self.conn.execute("SELECT * FROM question_candidates WHERE id=?", (cid,)).fetchone()
        if row is None:
            return None
        d = dict(row)
        d["meta"] = json.loads(d["meta"] or "{}")
        return Candidate(**d)

    def all(self, status: str | None = None) -> list[Candidate]:
        q, args = "SELECT id FROM question_candidates", []
        if status:
            q, args = q + " WHERE status=?", [status]
        return [c for (i,) in self.conn.execute(q + " ORDER BY id", args)
                if (c := self.get(i)) is not None]

    def _decide(self, c: Candidate, status: str, note: str) -> None:
        with self.store.tx() as x:
            x.execute("UPDATE question_candidates SET status=?, note=?, decided_at=? WHERE id=?",
                      (status, note.strip(), time.time(), c.id))

    def adopt(self, c: Candidate, by: str, interest: int = 3, tractability: int = 3,
              priority: bool = True) -> OpenProblem:
        """The question joins the open-problem list, raised from the knowledge base.
        Adopted (`priority`), it is formalized ahead of the list's other entries;
        listed, it is a plain entry, taken in their order."""
        m = c.meta
        rationale = " ".join(x for x in (
            m.get("rationale", ""),
            f"It moves {m['baseline']} along {m.get('axis', 'one axis')}: {m['delta']}."
            if m.get("baseline") and m.get("delta") else "",
            f"Evidence: {m['evidence']}" if m.get("evidence") else "") if x)
        p = OpenProblems(self.store).add(
            title=c.name.replace("_", " "), statement=c.question, origin="proposed",
            # The site's name, one word: "knowledge base" on a public page fails
            # its naming check (the publish of 2026-10-28 stopped on it).
            source="knowledgebase", rationale=rationale or "raised from the knowledgebase",
            topic=c.topic, tractability=tractability, interest=interest,
            found_by=f"proposer, adopted by {by}",
            meta={"candidate" if priority else "listed_from": c.ref, **{k: m[k] for k in ("axis", "baseline", "delta",
                                                          "pattern", "evidence_ids", "review")
                                       if k in m}})
        self._decide(c, "adopted" if priority else "listed", p.ref)
        return p

    def drop(self, c: Candidate, why: str) -> None:
        self._decide(c, "dropped", why)
