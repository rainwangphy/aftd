"""The knowledge base: a persistent DAG of Lean declarations.

Every unit of work is one Lean declaration (a `def`, `theorem`, `instance`, ...).
Edges point from a dependency to the declaration that uses it, so the graph is a
DAG and a topological order is a legal Lean compilation order.

Node lifecycle
--------------
    proposed  -> statement drafted, not yet elaborated by Lean
    stated    -> statement type-checks (with `sorry`); ready to be proved
    proving   -> claimed by a prover worker
    proved    -> compiles and `#print axioms` shows only trusted axioms
    stuck     -> exhausted its attempt budget; waiting for the manager
    split     -> superseded by a decomposition into lemmas (kept for provenance)
    rejected  -> withdrawn (ill-formed, duplicate, uninteresting)
"""

from __future__ import annotations

import json
import re
import sqlite3
import threading
import time
import uuid
from contextlib import contextmanager
from dataclasses import dataclass, field
from heapq import heapify, heappop, heappush
from pathlib import Path
from typing import Any, Iterator, Sequence

OPEN_STATUSES = ("proposed", "stated", "proving", "stuck")

SCHEMA = """
CREATE TABLE IF NOT EXISTS nodes (
    id          TEXT PRIMARY KEY,
    name        TEXT NOT NULL UNIQUE,      -- Lean declaration name inside namespace AFTD
    kind        TEXT NOT NULL,             -- def | theorem | abbrev | instance | structure | class
    topic       TEXT NOT NULL,
    informal    TEXT NOT NULL DEFAULT '',  -- natural-language statement
    doc         TEXT NOT NULL DEFAULT '',  -- Lean docstring
    statement   TEXT NOT NULL,             -- Lean signature, no `:=` body
    proof       TEXT NOT NULL DEFAULT '',  -- body: ':= by ...' / ':= ...'
    status      TEXT NOT NULL DEFAULT 'proposed',
    depth       INTEGER NOT NULL DEFAULT 0,
    attempts    INTEGER NOT NULL DEFAULT 0,
    interest    REAL    NOT NULL DEFAULT 0.0,
    imports     TEXT    NOT NULL DEFAULT '[]',  -- extra Mathlib modules (JSON list)
    last_error  TEXT    NOT NULL DEFAULT '',
    axioms      TEXT    NOT NULL DEFAULT '',
    origin      TEXT    NOT NULL DEFAULT '',   -- which agent/why
    meta        TEXT    NOT NULL DEFAULT '{}',
    created_at  REAL    NOT NULL,
    updated_at  REAL    NOT NULL,
    -- Order in which nodes reached `proved`. Append-only, so the REPL replay
    -- log only ever grows at the tail. 0 until a node is proved.
    proved_seq  INTEGER NOT NULL DEFAULT 0
);

-- src must be proved before dst can compile.
CREATE TABLE IF NOT EXISTS edges (
    src   TEXT NOT NULL REFERENCES nodes(id) ON DELETE CASCADE,
    dst   TEXT NOT NULL REFERENCES nodes(id) ON DELETE CASCADE,
    kind  TEXT NOT NULL DEFAULT 'dep',      -- dep | lemma_of
    PRIMARY KEY (src, dst)
);

CREATE TABLE IF NOT EXISTS events (
    id       INTEGER PRIMARY KEY AUTOINCREMENT,
    ts       REAL NOT NULL,
    agent    TEXT NOT NULL,
    node_id  TEXT,
    kind     TEXT NOT NULL,
    payload  TEXT NOT NULL DEFAULT '{}'
);

CREATE TABLE IF NOT EXISTS topics (
    name        TEXT PRIMARY KEY,
    domain      TEXT NOT NULL DEFAULT '',
    title       TEXT NOT NULL DEFAULT '',
    description TEXT NOT NULL DEFAULT '',
    target      INTEGER NOT NULL DEFAULT 20,   -- desired number of proved theorems
    notes       TEXT NOT NULL DEFAULT ''
);

CREATE TABLE IF NOT EXISTS usage (
    id        INTEGER PRIMARY KEY AUTOINCREMENT,
    ts        REAL NOT NULL,
    agent     TEXT NOT NULL,
    model     TEXT NOT NULL,
    input_tokens INTEGER NOT NULL DEFAULT 0,
    output_tokens INTEGER NOT NULL DEFAULT 0,
    cache_read INTEGER NOT NULL DEFAULT 0,
    cache_write INTEGER NOT NULL DEFAULT 0
);

-- Long-term memory (see kb/memory.py). Every attempt at a statement, never
-- overwritten: what was tried, how it ended, where it got stuck.
CREATE TABLE IF NOT EXISTS attempts (
    id            INTEGER PRIMARY KEY AUTOINCREMENT,
    ts            REAL NOT NULL,
    node_id       TEXT,
    name          TEXT NOT NULL DEFAULT '',
    fingerprint   TEXT NOT NULL DEFAULT '',
    agent         TEXT NOT NULL DEFAULT '',
    model         TEXT NOT NULL DEFAULT '',
    effort        TEXT NOT NULL DEFAULT '',
    kind          TEXT NOT NULL,             -- prove | decompose | triage | retire | propose | formalize | experiment | question | roundtrip
    channel       TEXT NOT NULL DEFAULT '',  -- failed_path | stuck_point | counterexample | toy_example | decision
    outcome       TEXT NOT NULL,             -- proved | failed | decomposed | problem | rejected | blocked | budget | infra_error | ...
    failure_class TEXT NOT NULL DEFAULT '',
    approach      TEXT NOT NULL DEFAULT '',
    error_excerpt TEXT NOT NULL DEFAULT '',
    lemmas_wanted TEXT NOT NULL DEFAULT '[]',
    turns         INTEGER NOT NULL DEFAULT 0,
    elapsed       REAL NOT NULL DEFAULT 0,
    cost_usd      REAL NOT NULL DEFAULT 0,
    meta          TEXT NOT NULL DEFAULT '{}'
);

-- What is known about a mathematical statement, whatever it was called: the
-- verdict that decides whether it may be tried again.
CREATE TABLE IF NOT EXISTS statement_memory (
    fingerprint        TEXT PRIMARY KEY,         -- text level, see lean/source.py
    elab_fp            TEXT NOT NULL DEFAULT '', -- elaborated type, when Lean was available
    canonical          TEXT NOT NULL DEFAULT '',
    kind               TEXT NOT NULL DEFAULT 'theorem',
    statement          TEXT NOT NULL DEFAULT '',
    informal           TEXT NOT NULL DEFAULT '',
    topic              TEXT NOT NULL DEFAULT '',
    names              TEXT NOT NULL DEFAULT '[]',
    verdict            TEXT NOT NULL,
    evidence           TEXT NOT NULL DEFAULT '',
    attempts_total     INTEGER NOT NULL DEFAULT 0,
    cost_total         REAL NOT NULL DEFAULT 0,
    kb_size_at_verdict INTEGER NOT NULL DEFAULT 0,
    seq_at_verdict     INTEGER NOT NULL DEFAULT 0,  -- max proved_seq then
    strength           TEXT NOT NULL DEFAULT 'agents',
    retries            INTEGER NOT NULL DEFAULT 0,
    retry_after        REAL,                        -- NULL: never by the clock alone
    unblocked          TEXT NOT NULL DEFAULT '',    -- why a maintainer lifted it
    created_at         REAL NOT NULL,
    updated_at         REAL NOT NULL
);

-- Lean's per-tactic goal states for a proved theorem (agents/interpreter.py,
-- `trace_record`), for the site's proof stepper. Kept out of `nodes.meta`:
-- a trace is tens of kilobytes, and meta is parsed every time a node is read.
-- `source_hash` ties it to the source it was taken from; `error` records a
-- proof that did not re-elaborate, so a backfill does not retry it forever.
CREATE TABLE IF NOT EXISTS traces (
    node_id     TEXT PRIMARY KEY,
    source_hash TEXT NOT NULL,
    steps       INTEGER NOT NULL DEFAULT 0,
    data        TEXT NOT NULL DEFAULT '',
    error       TEXT NOT NULL DEFAULT '',
    elapsed     REAL NOT NULL DEFAULT 0,
    created_at  REAL NOT NULL
);

-- Answers the Recaller gave (agents/recall.py), reused while memory is
-- unchanged: `stamp` is what memory looked like when the answer was written.
CREATE TABLE IF NOT EXISTS recall_cache (
    key        TEXT PRIMARY KEY,
    stamp      TEXT NOT NULL,
    question   TEXT NOT NULL DEFAULT '',
    scope      TEXT NOT NULL DEFAULT '{}',
    found      INTEGER NOT NULL DEFAULT 0,
    answer     TEXT NOT NULL DEFAULT '',
    cites      TEXT NOT NULL DEFAULT '[]',
    turns      INTEGER NOT NULL DEFAULT 0,
    subcalls   INTEGER NOT NULL DEFAULT 0,
    created_at REAL NOT NULL
);
"""

INDEXES = """
CREATE INDEX IF NOT EXISTS nodes_status ON nodes(status);
CREATE INDEX IF NOT EXISTS nodes_topic  ON nodes(topic);
CREATE INDEX IF NOT EXISTS edges_dst ON edges(dst);
CREATE INDEX IF NOT EXISTS events_node ON events(node_id);
CREATE INDEX IF NOT EXISTS topics_domain ON topics(domain);
CREATE INDEX IF NOT EXISTS attempts_fp ON attempts(fingerprint);
CREATE INDEX IF NOT EXISTS attempts_node ON attempts(node_id);
CREATE INDEX IF NOT EXISTS memory_elab ON statement_memory(elab_fp);
CREATE INDEX IF NOT EXISTS memory_topic ON statement_memory(topic);
"""


# Where a declaration actually begins, once any `... in` prefix commands and
# attributes are skipped. Prefix commands never contain these keywords.
_DECL_KEYWORD = re.compile(
    r"(?:\A|\n|\bin\s+)((?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque)\b)"
)


def join_body(stmt: str, body: str) -> str:
    """`stmt body`, except an equation-style body (`| pat => ...` arms over
    several lines) starts on a line of its own, indented like its other
    arms. Lean wants every arm at a column no less than the first one, so
    the first arm cannot sit at the end of the signature line while the rest
    are on lines of their own. Constructors of an inductive have no such
    rule, and stay where they are."""
    m = _DECL_KEYWORD.search(re.sub(r"/-.*?-/", "", stmt, flags=re.S))
    if (body.startswith("|") and "\n" in body
            and not (m and m.group(1).endswith(("structure", "class", "inductive")))):
        arms = [l for l in body.splitlines()[1:] if l.lstrip().startswith("|")]
        indent = len(arms[0]) - len(arms[0].lstrip()) if arms else 2
        return f"{stmt}\n{' ' * indent}{body}"
    return f"{stmt} {body}"


# Kinds whose declaration may be complete without a body.
BODYLESS_KINDS = ("structure", "class", "inductive")

@dataclass
class Node:
    id: str
    name: str
    kind: str
    topic: str
    statement: str
    informal: str = ""
    doc: str = ""
    proof: str = ""
    status: str = "proposed"
    depth: int = 0
    attempts: int = 0
    interest: float = 0.0
    imports: list[str] = field(default_factory=list)
    last_error: str = ""
    axioms: str = ""
    origin: str = ""
    meta: dict[str, Any] = field(default_factory=dict)
    created_at: float = 0.0
    updated_at: float = 0.0
    proved_seq: int = 0

    @classmethod
    def from_row(cls, row: sqlite3.Row) -> "Node":
        d = dict(row)
        d["imports"] = json.loads(d["imports"])
        d["meta"] = json.loads(d["meta"])
        return cls(**d)

    def signature(self) -> str:
        """What a downstream agent needs to *use* this node: no proof body."""
        head = f"/-- {self.doc} -/\n" if self.doc else ""
        return f"{head}{self.statement}"

    def source(self) -> str:
        """Full Lean source for this declaration.

        The doc comment has to land immediately before the declaration keyword.
        A statement may open with prefix commands -- `universe u in`,
        `open Foo in`, `set_option ... in` -- and a doc comment placed ahead of
        those binds to nothing, which is a parse error. That error never shows
        up when the proof is checked (`verify_proof` elaborates the statement
        without the doc comment); it shows up later, when this source is
        replayed into the REPL or built offline by `lake`.
        """
        # A structure or class may have no body at all (`structure B extends
        # A`, no new fields), nor an inductive whose constructors share its
        # first line; anything else without one is a statement whose proof
        # is still to come.
        body = self.proof.strip() or ("" if self.kind in BODYLESS_KINDS else ":= by sorry")
        stmt = self.statement.strip()
        if self.doc:
            # `-/` inside the text would close the comment early and swallow the code.
            doc = f"/-- {self.doc.replace('-/', '- /')} -/"
            m = _DECL_KEYWORD.search(stmt)
            if m and m.start(1) > 0:
                head, tail = stmt[: m.start(1)].rstrip(), stmt[m.start(1) :]
                decl = join_body(f"{head}\n{doc}\n{tail}", body)
            else:
                decl = join_body(f"{doc}\n{stmt}", body)
        else:
            decl = join_body(stmt, body)
        # Helper lemmas the prover supplied alongside the proof are part of what
        # Lean verified, so they are part of the source. Leaving them out makes
        # the proof reference names that do not exist -- which does not show up
        # until the declaration is replayed into a REPL or built by `lake`.
        from ..lean.source import name_anonymous_local_instances

        helpers = name_anonymous_local_instances(
            (self.meta.get("helpers") or "").strip(), self.name
        )
        return f"{helpers}\n\n{decl}\n" if helpers else f"{decl}\n"


class Store:
    def __init__(self, path: str | Path):
        self.path = Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        # One connection per thread: the Prover's workers, the formalize
        # workers, the recall prefetch and every LLM call's usage row write
        # from their own threads, and one shared connection gave "another row
        # available", "bad parameter or other API misuse" and a None row that
        # ended a lane's loop (2026-11-03).
        self._local = threading.local()
        self._conns: list[sqlite3.Connection] = []
        self._conns_lock = threading.Lock()
        self.conn.executescript(SCHEMA)
        self._migrate()
        self.conn.executescript(INDEXES)
        self.conn.commit()

    @property
    def conn(self) -> sqlite3.Connection:
        c = getattr(self._local, "conn", None)
        if c is None:
            # Wait out a long writer rather than fail: on 2026-10-25 a lane's
            # loop died on "database is locked" two minutes after the inbox started.
            c = sqlite3.connect(self.path, timeout=300, check_same_thread=False)
            c.row_factory = sqlite3.Row
            c.execute("PRAGMA journal_mode=WAL")
            c.execute("PRAGMA foreign_keys=ON")
            self._local.conn = c
            with self._conns_lock:
                self._conns.append(c)
        return c

    def _migrate(self) -> None:
        """Add columns introduced after a database was first created."""
        for table, column, decl in (
            ("topics", "domain", "TEXT NOT NULL DEFAULT ''"),
            ("nodes", "proved_seq", "INTEGER NOT NULL DEFAULT 0"),
        ):
            cols = {r["name"] for r in self.conn.execute(f"PRAGMA table_info({table})")}
            if cols and column not in cols:
                self.conn.execute(f"ALTER TABLE {table} ADD COLUMN {column} {decl}")
        self._backfill_proved_seq()

    def _backfill_proved_seq(self) -> None:
        """Give pre-existing proved nodes a sequence, best-effort by proof time.

        `updated_at` is the closest record of when a node was proved in a
        database written before this column existed. The exact order among
        already-proved nodes does not matter -- only that it is fixed from now
        on, so the replay log stops reshuffling underneath the REPL session.
        """
        rows = self.conn.execute(
            "SELECT id FROM nodes WHERE status='proved' AND proved_seq=0"
            " ORDER BY updated_at, id"
        ).fetchall()
        if not rows:
            return
        nxt = self.conn.execute(
            "SELECT COALESCE(MAX(proved_seq), 0) FROM nodes"
        ).fetchone()[0]
        for r in rows:
            nxt += 1
            self.conn.execute(
                "UPDATE nodes SET proved_seq=? WHERE id=?", (nxt, r["id"])
            )

    # ------------------------------------------------------------------ misc
    @contextmanager
    def tx(self) -> Iterator[sqlite3.Connection]:
        with self.conn:
            yield self.conn

    def close(self) -> None:
        with self._conns_lock:
            conns, self._conns = self._conns, []
        for c in conns:
            c.close()
        self._local = threading.local()

    def log(
        self, agent: str, event: str, node: str | None = None, **payload: Any
    ) -> None:
        """Append to the audit log. Parameters are named `event`/`node` so that
        callers can put `kind=` and `node_id=` in the payload."""
        with self.tx() as c:
            c.execute(
                "INSERT INTO events (ts, agent, node_id, kind, payload) VALUES (?,?,?,?,?)",
                (time.time(), agent, node, event, json.dumps(payload, default=str)),
            )

    def record_usage(self, agent: str, model: str, usage: Any) -> None:
        with self.tx() as c:
            c.execute(
                "INSERT INTO usage (ts, agent, model, input_tokens, output_tokens,"
                " cache_read, cache_write) VALUES (?,?,?,?,?,?,?)",
                (
                    time.time(),
                    agent,
                    model,
                    getattr(usage, "input_tokens", 0) or 0,
                    getattr(usage, "output_tokens", 0) or 0,
                    getattr(usage, "cache_read_input_tokens", 0) or 0,
                    getattr(usage, "cache_creation_input_tokens", 0) or 0,
                ),
            )

    # ----------------------------------------------------------------- nodes
    @staticmethod
    def _next_proved_seq(c: sqlite3.Connection) -> int:
        """The next slot in the append-only replay order. See `proved_in_order`."""
        return c.execute(
            "SELECT COALESCE(MAX(proved_seq), 0) + 1 FROM nodes"
        ).fetchone()[0]

    def add_node(
        self,
        *,
        name: str,
        kind: str,
        topic: str,
        statement: str,
        informal: str = "",
        doc: str = "",
        proof: str = "",
        status: str = "proposed",
        depth: int = 0,
        interest: float = 0.0,
        imports: Sequence[str] = (),
        origin: str = "",
        meta: dict[str, Any] | None = None,
    ) -> Node:
        now = time.time()
        nid = uuid.uuid4().hex[:12]
        with self.tx() as c:
            # A definition that type-checks is inserted already `proved`, so it
            # never reaches `update` -- it has to claim its replay slot here.
            seq = self._next_proved_seq(c) if status == "proved" else 0
            c.execute(
                "INSERT INTO nodes (id,name,kind,topic,informal,doc,statement,proof,status,"
                "depth,attempts,interest,imports,last_error,axioms,origin,meta,created_at,updated_at,"
                "proved_seq)"
                " VALUES (?,?,?,?,?,?,?,?,?,?,0,?,?,'','',?,?,?,?,?)",
                (
                    nid,
                    name,
                    kind,
                    topic,
                    informal,
                    doc,
                    statement,
                    proof,
                    status,
                    depth,
                    interest,
                    json.dumps(list(imports)),
                    origin,
                    json.dumps(meta or {}),
                    now,
                    now,
                    seq,
                ),
            )
        return self.get(nid)  # type: ignore[return-value]

    def get(self, node_id: str) -> Node | None:
        row = self.conn.execute("SELECT * FROM nodes WHERE id=?", (node_id,)).fetchone()
        return Node.from_row(row) if row else None

    def by_name(self, name: str) -> Node | None:
        row = self.conn.execute("SELECT * FROM nodes WHERE name=?", (name,)).fetchone()
        return Node.from_row(row) if row else None

    def update(self, node_id: str, *, meta_patch: dict[str, Any] | None = None,
               **fields: Any) -> None:
        if not fields and meta_patch is None:
            return
        if meta_patch is not None and "meta" in fields:
            raise ValueError("use either meta or meta_patch, not both")
        if "imports" in fields:
            fields["imports"] = json.dumps(list(fields["imports"]))
        if "meta" in fields:
            fields["meta"] = json.dumps(fields["meta"])
        fields["updated_at"] = time.time()
        with self.tx() as c:
            if fields.get("status") == "proved":
                cur = c.execute(
                    "SELECT proved_seq FROM nodes WHERE id=?", (node_id,)
                ).fetchone()
                if cur is not None and not cur["proved_seq"]:
                    fields["proved_seq"] = self._next_proved_seq(c)
            sets = ", ".join(f"{k}=?" for k in fields)
            values = list(fields.values())
            if meta_patch:
                updates = ", ".join("?, json(?)" for _ in meta_patch)
                sets += f", meta=json_set(COALESCE(meta, '{{}}'), {updates})"
                for key, value in meta_patch.items():
                    values.extend((f"$.{json.dumps(key)}", json.dumps(value)))
            c.execute(
                f"UPDATE nodes SET {sets} WHERE id=?", (*values, node_id)
            )

    def remove_node(self, node_id: str) -> None:
        """Take out a node that should never have been stored, with its edges.
        Only for a node nothing depends on yet; anything that failed on its
        merits is rejected instead, which keeps its name retired."""
        with self.tx() as c:
            if c.execute("SELECT 1 FROM edges WHERE src=?", (node_id,)).fetchone():
                raise ValueError(f"{node_id} has dependents")
            c.execute("DELETE FROM edges WHERE dst=?", (node_id,))
            c.execute("DELETE FROM traces WHERE node_id=?", (node_id,))
            c.execute("DELETE FROM nodes WHERE id=?", (node_id,))

    def bump_attempts(self, node_id: str) -> int:
        with self.tx() as c:
            c.execute(
                "UPDATE nodes SET attempts=attempts+1, updated_at=? WHERE id=?",
                (time.time(), node_id),
            )
        n = self.get(node_id)
        return n.attempts if n else 0

    def nodes(
        self,
        status: str | Sequence[str] | None = None,
        topic: str | None = None,
        limit: int | None = None,
        domains: Sequence[str] | None = None,
    ) -> list[Node]:
        q, args = "SELECT * FROM nodes WHERE 1=1", []
        if status:
            ss = [status] if isinstance(status, str) else list(status)
            q += f" AND status IN ({','.join('?' * len(ss))})"
            args += ss
        if topic:
            q += " AND topic=?"
            args.append(topic)
        if domains:
            q += (
                " AND topic IN (SELECT name FROM topics WHERE domain IN "
                f"({','.join('?' * len(domains))}))"
            )
            args += list(domains)
        if limit and int(limit) > 0:
            q += f" ORDER BY created_at LIMIT {int(limit)}"
            return [Node.from_row(r) for r in self.conn.execute(q, args)]
        # Sorting full proof rows in SQLite can exhaust the temporary disk
        # during replay and dependency discovery. We already need the whole
        # list here, so sort its references in place.
        nodes = [Node.from_row(r) for r in self.conn.execute(q, args)]
        nodes.sort(key=lambda node: node.created_at)
        return nodes

    def search(
        self, query: str, limit: int = 25, include_failed: bool = False
    ) -> list[Node]:
        """Live nodes matching `query`; with `include_failed`, retired ones too.

        Retired nodes are left out by default because most callers want what
        can be built on. Whoever is about to *propose* wants the opposite as
        well: what was tried here and did not survive, and why.
        """
        like = f"%{query}%"
        statuses = "'stated','proving','proved','stuck'" + (
            ",'rejected'" if include_failed else ""
        )
        rows = self.conn.execute(
            f"SELECT * FROM nodes WHERE status IN ({statuses}) AND ("
            " name LIKE ? OR informal LIKE ? OR statement LIKE ? OR topic LIKE ? OR doc LIKE ?)"
            " ORDER BY (status='proved') DESC, (status='rejected'), created_at LIMIT ?",
            (like, like, like, like, like, limit),
        )
        return [Node.from_row(r) for r in rows]

    # ----------------------------------------------------------------- edges
    def add_edge(self, src_id: str, dst_id: str, kind: str = "dep") -> None:
        """Add `src -> dst`. Refuses to create a cycle."""
        if src_id == dst_id:
            raise ValueError("self-dependency")
        # A competing writer can outlast SQLite's busy handler. Retry the
        # whole edge check after rollback, since the graph may have changed.
        for attempt in range(3):
            if dst_id in self.ancestors(src_id):
                raise ValueError(f"edge {src_id}->{dst_id} would create a cycle")
            try:
                with self.tx() as c:
                    c.execute(
                        "INSERT OR REPLACE INTO edges (src,dst,kind) VALUES (?,?,?)",
                        (src_id, dst_id, kind),
                    )
                return
            except sqlite3.OperationalError as exc:
                if attempt == 2 or getattr(exc, "sqlite_errorcode", 0) & 255 != sqlite3.SQLITE_BUSY:
                    raise
                time.sleep(0.1 * (attempt + 1))

    def direct_deps(self, node_id: str) -> list[Node]:
        rows = self.conn.execute(
            "SELECT n.* FROM edges e JOIN nodes n ON n.id=e.src WHERE e.dst=?",
            (node_id,),
        )
        return [Node.from_row(r) for r in rows]

    def dependents(self, node_id: str) -> list[Node]:
        rows = self.conn.execute(
            "SELECT n.* FROM edges e JOIN nodes n ON n.id=e.dst WHERE e.src=?",
            (node_id,),
        )
        return [Node.from_row(r) for r in rows]

    def ancestors(self, node_id: str) -> set[str]:
        """All transitive dependencies of `node_id` (things it needs)."""
        seen: set[str] = set()
        stack = [node_id]
        while stack:
            cur = stack.pop()
            for r in self.conn.execute("SELECT src FROM edges WHERE dst=?", (cur,)):
                if r["src"] not in seen:
                    seen.add(r["src"])
                    stack.append(r["src"])
        return seen

    def proved_in_order(self) -> list[Node]:
        """All proved nodes in a deterministic topological order.

        This is the replay log for the Lean REPL, so the order must be stable
        *and* append-only: a session that has already applied the first k
        declarations replays only what comes after them, and any reshuffling of
        that prefix forces a restart (~2 minutes of `import Mathlib`).

        Ties are therefore broken by `proved_seq` -- the order in which nodes
        were proved -- not by creation time. Proving a node that was proposed
        long ago used to slot it into the middle of the log and invalidate the
        live session. Proof order is itself a topological order (a node cannot
        be proved before its dependencies), so this costs nothing in
        correctness; the sort below still enforces that independently.
        """
        nodes = {n.id: n for n in self.nodes(status="proved")}
        if not nodes:
            return []
        preds: dict[str, set[str]] = {i: set() for i in nodes}
        succs: dict[str, set[str]] = {i: set() for i in nodes}
        for r in self.conn.execute("SELECT src, dst FROM edges"):
            if r["src"] in nodes and r["dst"] in nodes:
                preds[r["dst"]].add(r["src"])
                succs[r["src"]].add(r["dst"])
        key = lambda i: (nodes[i].proved_seq, nodes[i].created_at, i)
        ready = [(key(i), i) for i, p in preds.items() if not p]
        heapify(ready)
        out: list[Node] = []
        done: set[str] = set()
        while ready:
            _, cur = heappop(ready)
            out.append(nodes[cur])
            done.add(cur)
            for d in succs[cur]:
                preds[d].discard(cur)
                if not preds[d] and d not in done:
                    heappush(ready, (key(d), d))
        if len(out) != len(nodes):  # a cycle slipped in among proved nodes
            missing = [nodes[i] for i in nodes if i not in done]
            out.extend(
                sorted(missing, key=lambda n: (n.proved_seq, n.created_at, n.id))
            )
        return out

    def first_proved_at(self) -> dict[str, float]:
        """When each node was first proved: its first `node_proved` event. A
        node with none (a library import lands proved) is absent; its
        `created_at` is when."""
        return {r["node_id"]: r["t"] for r in self.conn.execute(
            "SELECT node_id, MIN(ts) t FROM events WHERE kind='node_proved'"
            " AND node_id IS NOT NULL GROUP BY node_id")}

    def domain_of_node(self, name: str) -> str:
        """Which curriculum domain a node belongs to, via its topic.

        The Lean module layout mirrors the curriculum, and this is the only
        place that mapping exists.
        """
        row = self.conn.execute(
            "SELECT t.domain d FROM nodes n JOIN topics t ON t.name = n.topic"
            " WHERE n.name = ?",
            (name,),
        ).fetchone()
        return (row["d"] or "") if row else ""

    def name_taken(self, name: str) -> bool:
        """Retired names count: the column is UNIQUE, and a retired statement
        coming back under its old name is exactly the repeat memory exists to
        stop. It used to be let through here and then fail on the constraint."""
        row = self.conn.execute(
            "SELECT 1 FROM nodes WHERE LOWER(name)=LOWER(?)", (name,)
        ).fetchone()
        return row is not None

    def module_owner(self, name: str) -> str:
        """The live node whose Lean module `name` would be written to, or "".
        `spider_tree` and `SpiderTree` are one module: adding the one overwrote
        the other's file, and its failed build then deleted it."""
        from ..lean.source import module_suffix
        stem = module_suffix(name)
        rows = self.conn.execute("SELECT name FROM nodes WHERE status != 'rejected'")
        return next((n for (n,) in rows if n != name and module_suffix(n) == stem), "")

    def unproved_deps(self, node_id: str) -> list[Node]:
        return [d for d in self.direct_deps(node_id) if d.status != "proved"]

    def ready_to_prove(
        self, limit: int | None = None, domains: Sequence[str] | None = None
    ) -> list[Node]:
        """`stated`/`stuck` nodes whose direct dependencies are all proved.

        A parked open problem is left out: it already spent its decomposition
        budget, and proving it again from the same lemmas would only burn tokens.
        """
        out = []
        for n in self.nodes(status=["stated", "stuck"], domains=domains):
            if n.meta.get("parked"):
                continue
            if not self.unproved_deps(n.id):
                out.append(n)
        # Most worth proving first: the statement that brings the most
        # valuable goal closest to done (kb/priority.py).
        from .priority import rank

        out = rank(self, out)
        return out[:limit] if limit else out

    # ---------------------------------------------------------------- topics
    def upsert_topic(
        self,
        name: str,
        domain: str = "",
        title: str = "",
        description: str = "",
        target: int = 20,
        notes: str = "",
    ) -> None:
        with self.tx() as c:
            c.execute(
                "INSERT INTO topics (name,domain,title,description,target,notes)"
                " VALUES (?,?,?,?,?,?)"
                " ON CONFLICT(name) DO UPDATE SET domain=excluded.domain,"
                " title=excluded.title, description=excluded.description,"
                " target=excluded.target",
                (name, domain, title, description, target, notes),
            )

    def topics(self, domains: Sequence[str] | None = None) -> list[dict[str, Any]]:
        q, args = "SELECT * FROM topics", []
        if domains:
            q += f" WHERE domain IN ({','.join('?' * len(domains))})"
            args += list(domains)
        q += " ORDER BY domain, name"
        return [dict(r) for r in self.conn.execute(q, args)]

    def prune_topics(self, keep: Sequence[str]) -> list[str]:
        """Drop topics that left the curriculum, unless nodes still reference them.

        The curriculum is code, so it changes; a renamed topic would otherwise
        linger in the database forever and skew the coverage report.
        """
        keep_set = set(keep)
        stale = [t["name"] for t in self.topics() if t["name"] not in keep_set]
        removed = []
        for name in stale:
            used = self.conn.execute(
                "SELECT 1 FROM nodes WHERE topic=? LIMIT 1", (name,)
            ).fetchone()
            if used:
                continue
            with self.tx() as c:
                c.execute("DELETE FROM topics WHERE name=?", (name,))
            removed.append(name)
        return removed

    def topic_domain(self, topic: str) -> str:
        row = self.conn.execute(
            "SELECT domain FROM topics WHERE name=?", (topic,)
        ).fetchone()
        return row["domain"] if row else ""

    def domains(self) -> list[dict[str, Any]]:
        """Per-domain roll-up of the topic coverage."""
        agg: dict[str, dict[str, Any]] = {}
        for r in self.coverage():
            d = agg.setdefault(
                r["domain"] or "(none)",
                {
                    "domain": r["domain"] or "(none)",
                    "topics": 0,
                    "proved": 0,
                    "open": 0,
                    "target": 0,
                    "deficit": 0,
                },
            )
            d["topics"] += 1
            for k in ("proved", "open", "target", "deficit"):
                d[k] += r[k]
        return sorted(agg.values(), key=lambda d: -d["deficit"])

    def coverage(self, domains: Sequence[str] | None = None) -> list[dict[str, Any]]:
        """Per-topic progress, used by the scheduler to steer the proposer."""
        out = []
        for t in self.topics(domains):
            counts = {
                s: 0
                for s in (
                    "proposed",
                    "stated",
                    "proving",
                    "proved",
                    "stuck",
                    "split",
                    "rejected",
                )
            }
            for r in self.conn.execute(
                "SELECT status, COUNT(*) c FROM nodes WHERE topic=? GROUP BY status",
                (t["name"],),
            ):
                counts[r["status"]] = r["c"]
            open_n = sum(counts[s] for s in OPEN_STATUSES)
            # A topic's target is for the agents' own work. Lean imported
            # from a library counts as proved but not toward it: otherwise one
            # import fills the topic, and the scheduler never sends the
            # Proposer there again.
            imported = self.conn.execute(
                "SELECT COUNT(*) FROM nodes WHERE topic=? AND status='proved'"
                " AND json_extract(meta, '$.lean_from') IS NOT NULL",
                (t["name"],),
            ).fetchone()[0]
            out.append(
                {
                    **t,
                    **counts,
                    "imported": imported,
                    "open": open_n,
                    "deficit": max(0, t["target"] - (counts["proved"] - imported)),
                }
            )
        out.sort(key=lambda d: (-d["deficit"], d["name"]))
        return out

    # ---------------------------------------------------------------- traces
    def set_trace(
        self,
        node_id: str,
        source_hash: str,
        data: dict | None,
        *,
        error: str = "",
        elapsed: float = 0.0,
    ) -> None:
        """Store a node's tactic trace (or why there is none). Does not touch
        the node itself, so its `updated_at` -- the date the site shows as
        "Verified" -- stays when it was proved."""
        with self.tx() as c:
            c.execute(
                "INSERT OR REPLACE INTO traces"
                " (node_id, source_hash, steps, data, error, elapsed, created_at)"
                " VALUES (?, ?, ?, ?, ?, ?, ?)",
                (
                    node_id,
                    source_hash,
                    len((data or {}).get("steps") or []),
                    json.dumps(data, ensure_ascii=False, separators=(",", ":")) if data else "",
                    error,
                    round(elapsed, 3),
                    time.time(),
                ),
            )

    def trace_row(self, node_id: str) -> sqlite3.Row | None:
        return self.conn.execute(
            "SELECT * FROM traces WHERE node_id=?", (node_id,)
        ).fetchone()

    def get_trace(self, node_id: str, source_hash: str | None = None) -> dict | None:
        """The stored trace, if there is one -- and, given `source_hash`, only
        if it was taken from that very source."""
        r = self.trace_row(node_id)
        if r is None or not r["data"]:
            return None
        if source_hash is not None and r["source_hash"] != source_hash:
            return None
        return json.loads(r["data"])

    def trace_hashes(self) -> dict[str, tuple[str, bool]]:
        """node id -> (source hash, has data) for every stored trace row."""
        return {
            r["node_id"]: (r["source_hash"], bool(r["ok"]))
            for r in self.conn.execute(
                "SELECT node_id, source_hash, data != '' AS ok FROM traces"
            )
        }

    def stats(self) -> dict[str, Any]:
        counts = {
            r["status"]: r["c"]
            for r in self.conn.execute(
                "SELECT status, COUNT(*) c FROM nodes GROUP BY status"
            )
        }
        u = self.conn.execute(
            "SELECT COALESCE(SUM(input_tokens),0) i, COALESCE(SUM(output_tokens),0) o,"
            " COALESCE(SUM(cache_read),0) cr, COALESCE(SUM(cache_write),0) cw FROM usage"
        ).fetchone()
        return {
            "counts": counts,
            "total": sum(counts.values()),
            "edges": self.conn.execute("SELECT COUNT(*) c FROM edges").fetchone()["c"],
            "tokens": {
                "input": u["i"],
                "output": u["o"],
                "cache_read": u["cr"],
                "cache_write": u["cw"],
            },
        }
