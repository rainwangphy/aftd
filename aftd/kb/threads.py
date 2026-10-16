"""Research threads: hard questions worked on across days, not dropped by the next paper.

Each day's run reads new papers, and what it states for them is what it then
works on. A question that needs more than one day -- an open problem's main
statement, a conjecture the computations support -- is kept for Claude Code
and then, in practice, never looked at again: the next day brings its own
papers. A thread is the commitment to keep going on one such question.

A thread has a goal (a knowledge-base theorem, unproved) and a journal. Each
day the run works the threads whose turn it is (`today`: the least recently
worked first) and writes one session entry per thread: what it tried, what it
found, what to do next. The next session starts from that entry and from the
thread's ladder -- the goal, the unproved statements beneath it, and every
node added for it (`meta.thread`) -- instead of from nothing.

What counts as progress is decided mechanically, not by the journal's prose:
a session records which of the thread's nodes are proved, and a session in
which none became proved since the one before is a stalled one. After
`thread_stall_sessions` stalled sessions in a row the thread is paused, so
the slot goes to another question; `resume` brings it back, with a reason.
A thread closes itself when its goal is settled: proved, refuted (a negation
of it proved, or memory's verdict `disproved`), or withdrawn.

Stored status: `active`, `paused`, `closed`.
"""

from __future__ import annotations

import json
import sqlite3
import time
from dataclasses import dataclass, field
from typing import Any, Sequence

SCHEMA = """
CREATE TABLE IF NOT EXISTS threads (
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    goal        TEXT NOT NULL,              -- the knowledge-base theorem it is after
    title       TEXT NOT NULL DEFAULT '',
    why         TEXT NOT NULL DEFAULT '',   -- why it is worth days of work
    status      TEXT NOT NULL DEFAULT 'active',
    status_note TEXT NOT NULL DEFAULT '',
    opened_by   TEXT NOT NULL DEFAULT '',
    opened_day  TEXT NOT NULL DEFAULT '',
    opened_at   REAL NOT NULL,
    updated_at  REAL NOT NULL,
    meta        TEXT NOT NULL DEFAULT '{}'
);
-- The journal, never overwritten: one `session` entry per day worked, and the
-- thread's status changes.
CREATE TABLE IF NOT EXISTS thread_log (
    id         INTEGER PRIMARY KEY AUTOINCREMENT,
    thread_id  INTEGER NOT NULL,
    day        TEXT NOT NULL DEFAULT '',
    ts         REAL NOT NULL,
    agent      TEXT NOT NULL DEFAULT '',
    kind       TEXT NOT NULL,               -- opened | session | paused | resumed | closed
    tried      TEXT NOT NULL DEFAULT '',
    found      TEXT NOT NULL DEFAULT '',
    next       TEXT NOT NULL DEFAULT '',
    state      TEXT NOT NULL DEFAULT '{}'   -- the ladder when written: proved / open names
);
CREATE INDEX IF NOT EXISTS thread_log_thread ON thread_log(thread_id, id);
"""

STATUSES = ("active", "paused", "closed")
SETTLED = ("rejected", "split")


@dataclass
class Thread:
    id: int
    goal: str
    title: str = ""
    why: str = ""
    status: str = "active"
    status_note: str = ""
    opened_by: str = ""
    opened_day: str = ""
    opened_at: float = 0.0
    updated_at: float = 0.0
    meta: dict[str, Any] = field(default_factory=dict)

    @classmethod
    def from_row(cls, row: sqlite3.Row) -> "Thread":
        d = dict(row)
        d["meta"] = json.loads(d["meta"])
        return cls(**d)

    @property
    def ref(self) -> str:
        return f"RT-{self.id}"


def parse_ref(ref: int | str) -> int | None:
    try:
        return int(str(ref).upper().removeprefix("RT-"))
    except ValueError:
        return None


class Threads:
    """The threads, on the knowledge base's SQLite connection."""

    def __init__(self, store, *, stall_sessions: int = 3):
        self.store = store
        self.conn: sqlite3.Connection = store.conn
        self.stall_sessions = stall_sessions
        self.conn.executescript(SCHEMA)
        self.conn.commit()

    # ------------------------------------------------------------- records
    def get(self, ref: int | str) -> Thread | None:
        tid = parse_ref(ref)
        if tid is None:
            return None
        row = self.conn.execute("SELECT * FROM threads WHERE id=?", (tid,)).fetchone()
        return Thread.from_row(row) if row else None

    def all(self, status: str | Sequence[str] | None = None) -> list[Thread]:
        out = [Thread.from_row(r) for r in self.conn.execute("SELECT * FROM threads ORDER BY id")]
        if status:
            want = {status} if isinstance(status, str) else set(status)
            out = [t for t in out if t.status in want]
        return out

    def of_goal(self, goal: str) -> Thread | None:
        row = self.conn.execute(
            "SELECT * FROM threads WHERE goal=? AND status!='closed' ORDER BY id DESC", (goal,)
        ).fetchone()
        return Thread.from_row(row) if row else None

    def log(self, ref: int | str) -> list[dict[str, Any]]:
        out = []
        for r in self.conn.execute(
            "SELECT * FROM thread_log WHERE thread_id=? ORDER BY id", (parse_ref(ref),)
        ):
            d = dict(r)
            d["state"] = json.loads(d["state"])
            out.append(d)
        return out

    def _write_log(self, t: Thread, kind: str, *, day: str = "", agent: str = "",
                   tried: str = "", found: str = "", next: str = "",
                   state: dict | None = None) -> None:
        now = time.time()
        with self.store.tx() as c:
            c.execute(
                "INSERT INTO thread_log (thread_id,day,ts,agent,kind,tried,found,next,state)"
                " VALUES (?,?,?,?,?,?,?,?,?)",
                (t.id, day, now, agent, kind, tried.strip(), found.strip(), next.strip(),
                 json.dumps(state or {})),
            )
            c.execute("UPDATE threads SET updated_at=? WHERE id=?", (now, t.id))

    def _set_status(self, t: Thread, status: str, note: str, *, day: str = "",
                    agent: str = "") -> None:
        if status not in STATUSES:
            raise ValueError(f"status must be one of {STATUSES}")
        with self.store.tx() as c:
            c.execute("UPDATE threads SET status=?, status_note=?, updated_at=? WHERE id=?",
                      (status, note.strip(), time.time(), t.id))
        kind = {"active": "resumed", "paused": "paused", "closed": "closed"}[status]
        self._write_log(t, kind, day=day, agent=agent, found=note, state=self.state(t))

    # ------------------------------------------------------------ the ladder
    def ladder(self, t: Thread) -> list:
        """The thread's nodes: the goal, every node added for the thread
        (`meta.thread`), and the steps beneath the goal -- the theorems it
        depends on that are unproved, or were stated for the question
        (`original` or `lemma`), followed down through those.

        Library theorems the goal happens to use (literature, imports) are
        not the question's own work and are left out.
        """
        goal = self.store.by_name(t.goal)
        out, seen = [], set()

        def add(n) -> bool:
            if n is None or n.id in seen:
                return False
            seen.add(n.id)
            out.append(n)
            return True

        add(goal)
        for n in self.store.nodes():
            if (n.meta or {}).get("thread") == t.ref:
                add(n)
        pid = (goal.meta or {}).get("open_problem_id") if goal is not None else None
        if pid:
            # A list entry's main statement: the entry's partial results too.
            from .open_problems import OpenProblems

            p = OpenProblems(self.store).get(pid)
            for link in (p.links if p is not None else []):
                n = self.store.by_name(link.get("node", ""))
                if n is not None and n.kind == "theorem" and n.status not in SETTLED:
                    add(n)
        stack = [n for n in out if n.status not in SETTLED]
        while stack:
            for d in self.store.direct_deps(stack.pop().id):
                m = d.meta or {}
                if d.kind != "theorem" or d.status in SETTLED or m.get("lean_from"):
                    continue
                if (d.status != "proved" or m.get("provenance") in ("original", "lemma")) and add(d):
                    stack.append(d)
        return out

    def state(self, t: Thread) -> dict[str, list[str]]:
        nodes = self.ladder(t)
        return {
            "proved": sorted(n.name for n in nodes if n.status == "proved"),
            "open": sorted(n.name for n in nodes if n.status not in ("proved", *SETTLED)),
        }

    def last_session(self, t: Thread) -> dict[str, Any] | None:
        row = self.conn.execute(
            "SELECT * FROM thread_log WHERE thread_id=? AND kind IN ('session','opened','resumed')"
            " ORDER BY id DESC LIMIT 1", (t.id,)).fetchone()
        if row is None:
            return None
        d = dict(row)
        d["state"] = json.loads(d["state"])
        return d

    def stalled_sessions(self, t: Thread) -> int:
        """Sessions in a row, latest first, in which no node of the thread
        became proved. A `resumed` entry resets the count."""
        n = 0
        entries = [e for e in self.log(t.id) if e["kind"] in ("opened", "session", "resumed")]
        for prev, cur in zip(reversed(entries[:-1]), reversed(entries)):
            if cur["kind"] == "resumed":
                break
            if set(cur["state"].get("proved", [])) - set(prev["state"].get("proved", [])):
                break
            n += 1
        return n

    # ---------------------------------------------------------- life cycle
    def open(self, goal: str, *, why: str, title: str = "", agent: str = "",
             day: str = "") -> Thread:
        node = self.store.by_name(goal)
        if node is None:
            raise ValueError(f"no node {goal} in the knowledge base")
        if node.kind != "theorem":
            raise ValueError(f"{goal} is a {node.kind}; a thread is after a theorem")
        if node.status == "proved":
            raise ValueError(f"{goal} is already proved")
        if node.status in SETTLED:
            raise ValueError(f"{goal} is {node.status}")
        if not why.strip():
            raise ValueError("say why the question is worth days of work (--why)")
        other = self.of_goal(goal)
        if other is not None:
            raise ValueError(f"{goal} already has {other.ref} ({other.status})")
        now = time.time()
        with self.store.tx() as c:
            cur = c.execute(
                "INSERT INTO threads (goal,title,why,status,opened_by,opened_day,opened_at,"
                "updated_at,meta) VALUES (?,?,?,'active',?,?,?,?,'{}')",
                (goal, (title or node.informal.split("\n")[0])[:200], why.strip(), agent, day,
                 now, now),
            )
            tid = cur.lastrowid
        t = self.get(tid)
        self._write_log(t, "opened", day=day, agent=agent, found=why, state=self.state(t))
        return t

    def record_session(self, ref: int | str, *, tried: str, found: str, next: str,
                       agent: str = "", day: str = "") -> tuple[Thread, list[str], str]:
        """One day's work on a thread: (thread, nodes proved since the last
        session, what happened to the thread -- '' or why it was paused)."""
        t = self.get(ref)
        if t is None:
            raise ValueError(f"no thread {ref}")
        if t.status == "closed":
            raise ValueError(f"{t.ref} is closed: {t.status_note}")
        if not (tried.strip() and next.strip()):
            raise ValueError("a session says what was tried (--tried) and what comes next (--next)")
        prev = self.last_session(t)
        st = self.state(t)
        gained = sorted(set(st["proved"]) - set((prev or {}).get("state", {}).get("proved", [])))
        self._write_log(t, "session", day=day, agent=agent, tried=tried, found=found, next=next,
                        state=st)
        what = self.refresh_one(t, day=day)
        if not what and t.status == "active" and self.stalled_sessions(t) >= self.stall_sessions:
            what = (f"paused: {self.stall_sessions} sessions in a row with no statement of the "
                    "thread proved")
            self._set_status(t, "paused", what, day=day, agent="threads")
        return self.get(t.id), gained, what

    def pause(self, ref, why: str, *, agent: str = "", day: str = "") -> Thread:
        return self._change(ref, "paused", why, agent=agent, day=day, from_=("active",))

    def resume(self, ref, why: str, *, agent: str = "", day: str = "") -> Thread:
        return self._change(ref, "active", why, agent=agent, day=day, from_=("paused",))

    def close(self, ref, why: str, *, agent: str = "", day: str = "") -> Thread:
        return self._change(ref, "closed", why, agent=agent, day=day, from_=("active", "paused"))

    def _change(self, ref, status: str, why: str, *, agent: str, day: str,
                from_: tuple[str, ...]) -> Thread:
        t = self.get(ref)
        if t is None:
            raise ValueError(f"no thread {ref}")
        if t.status not in from_:
            raise ValueError(f"{t.ref} is {t.status}")
        if not why.strip():
            raise ValueError("give the reason (--why)")
        self._set_status(t, status, why, day=day, agent=agent)
        return self.get(t.id)

    def settled(self, t: Thread) -> str:
        """Why the goal no longer needs work, or ''."""
        goal = self.store.by_name(t.goal)
        if goal is None:
            return "its goal is no longer in the knowledge base"
        if goal.status == "proved":
            return f"solved: {goal.name} is proved"
        if goal.status in SETTLED:
            return f"its goal was {goal.status}"
        from .memory import Memory  # memory imports the store module only

        fp = (goal.meta or {}).get("fingerprint") or Memory.fingerprint_of(
            goal.kind, goal.statement)
        row = self.conn.execute(
            "SELECT verdict FROM statement_memory WHERE fingerprint=?", (fp,)).fetchone()
        if row is not None and row["verdict"] == "disproved":
            return f"refuted: memory records {goal.name} as disproved"
        return ""

    def refresh_one(self, t: Thread, *, day: str = "") -> str:
        if t.status == "closed":
            return ""
        why = self.settled(t)
        if why:
            self._set_status(t, "closed", why, day=day, agent="threads")
        return why

    def refresh(self, *, day: str = "") -> list[tuple[Thread, str]]:
        """Close the threads whose goal is settled; (thread, why) for each."""
        out = []
        for t in self.all(status=("active", "paused")):
            why = self.refresh_one(t, day=day)
            if why:
                out.append((t, why))
        return out

    # -------------------------------------------------------- today's work
    def today(self, n: int, *, day: str = "") -> list[Thread]:
        """The active threads whose turn it is: not yet worked today, the least
        recently worked first."""
        self.refresh(day=day)
        out = []
        for t in self.all(status="active"):
            last = self.last_session(t)
            worked_today = last is not None and last["kind"] == "session" and last["day"] == day
            if not worked_today:
                out.append((last["ts"] if last and last["kind"] == "session" else 0.0, t.id, t))
        out.sort(key=lambda x: (x[0], x[1]))
        return [t for _, _, t in out[:n]]

    def candidates(self, limit: int = 8) -> list[tuple[Any, str]]:
        """Unproved theorems a thread could be opened on, most promising first:
        an open problem's main statement or a posed question, kept for Claude
        Code, not parked, with partial results already proved beneath it."""
        from .open_problems import OpenProblems

        ops = OpenProblems(self.store)
        taken = {t.goal for t in self.all(status=("active", "paused"))}
        scored = []
        for n in self.store.nodes(status=["stated", "stuck"]):
            m = n.meta or {}
            if n.kind != "theorem" or n.name in taken or m.get("parked"):
                continue
            role = m.get("open_problem_role")
            question = m.get("provenance") == "original" and (m.get("pattern") or role == "statement")
            if not (role in ("statement", "negation") or question):
                continue
            score, why = 0.0, []
            if role in ("statement", "negation"):
                p = ops.get(m.get("open_problem_id")) if m.get("open_problem_id") else None
                if p is not None:
                    score += p.tractability * p.interest / 5
                    why.append(f"{p.ref}, tractability {p.tractability}, interest {p.interest}")
                else:
                    score += 2
            if m.get("pattern"):
                score += 2
                why.append(f"posed question ({m['pattern']})")
            if m.get("evidence"):
                score += 1
            partial = sum(1 for d in self.store.direct_deps(n.id) if d.status == "proved"
                          and (d.meta or {}).get("provenance") in ("original", "lemma"))
            if partial:
                score += min(partial, 3)
                why.append(f"{partial} step(s) beneath it proved")
            score -= min(n.attempts, 6) / 3
            scored.append((score, n.updated_at, n, "; ".join(why)))
        scored.sort(key=lambda x: (-x[0], -x[1]))
        return [(n, why) for _, _, n, why in scored[:limit]]


# ------------------------------------------------------------ the brief
def experiments_of(store, t: Thread, names: Sequence[str], limit: int = 12) -> list[dict]:
    """Experiments run for the thread: about one of its nodes, or tagged with it."""
    names = list(names)
    q = ("SELECT * FROM attempts WHERE kind='experiment' AND (json_extract(meta, '$.thread') = ?"
         + (f" OR name IN ({','.join('?' * len(names))})" if names else "")
         + ") ORDER BY id DESC LIMIT ?")
    out = []
    for r in store.conn.execute(q, [t.ref, *names, limit]):
        d = dict(r)
        d["lemmas_wanted"] = json.loads(d["lemmas_wanted"] or "[]")
        d["meta"] = json.loads(d["meta"] or "{}")
        out.append(d)
    return out[::-1]


def brief(threads: Threads, t: Thread, mem, *, journal: int = 8) -> list[str]:
    """Everything a session on the thread starts from, as Markdown."""
    store = threads.store
    goal = store.by_name(t.goal)
    entries = threads.log(t.id)
    sessions = [e for e in entries if e["kind"] == "session"]
    lines = [f"### {t.ref} · {t.title}",
             f"- goal: `{t.goal}`" + (f" [{goal.status}, {goal.attempts} attempt(s)]" if goal else ""),
             f"- opened {t.opened_day or '?'} by {t.opened_by or '?'}; {len(sessions)} session(s); "
             f"status {t.status}" + (f" ({t.status_note})" if t.status_note else ""),
             f"- why: {t.why}"]
    stalled = threads.stalled_sessions(t)
    if stalled:
        lines.append(f"- {stalled} session(s) in a row without a proof; the thread pauses at "
                     f"{threads.stall_sessions}")
    if goal is not None:
        lines += ["", goal.informal, "", "```lean", goal.statement, "```"]
    if entries:
        lines += ["", f"Journal (latest {min(journal, len(entries))} of {len(entries)}):"]
        for e in entries[-journal:]:
            lines.append(f"- {e['day'] or '?'} {e['kind']} by {e['agent'] or '?'}")
            for k in ("tried", "found", "next"):
                if e[k]:
                    lines.append(f"    {k}: {e[k]}")
    ladder = threads.ladder(t)
    proved = [n for n in ladder if n.status == "proved"]
    open_ = [n for n in ladder if n.status not in ("proved", *SETTLED) and n.name != t.goal]
    if proved:
        lines += ["", "Proved for the thread: " + ", ".join(f"`{n.name}`" for n in proved)]
    if open_:
        lines += ["", "Open beneath it:"]
        for n in open_:
            lines += [f"- `{n.name}` [{n.status}, {n.attempts} attempt(s)"
                      + (f", {n.meta['assigned_prover']}" if n.meta.get("assigned_prover") else "")
                      + f"]: {' '.join(n.informal.split())[:300]}"]
    tried = []
    for n in ladder:
        if n.status == "proved":
            continue
        tried += [a for a in mem.attempts(fingerprint=mem.node_fp(n), node_id=n.id)
                  if a["kind"] in ("prove", "decompose")]
    if tried:
        lines += ["", f"Proof attempts recorded ({len(tried)}, latest 6; `aftd memory show NAME "
                      "--trail` has each one's candidate):"]
        lines += [mem.attempt_line(a) for a in sorted(tried, key=lambda a: a["id"])[-6:]]
    exps = experiments_of(store, t, [n.name for n in ladder])
    if exps:
        lines += ["", f"Experiments ({len(exps)}, oldest first):"]
        lines += [mem.attempt_line(a) for a in exps]
    return lines + [""]
