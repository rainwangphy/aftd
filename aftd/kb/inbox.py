"""Claude Code's inbox: the one way work goes up from the cheap agents.

The agents do every task of the pipeline first -- stating, proving, judging
the questions they raise. A task too hard for them, or one they failed by the
rules (two stating tries, a split that still fails), they hand up here with
what they tried and why. Some kinds come here by design: a question the
Referee approved (what it refuses is dropped; what it approves Claude Code
adopts or drops), a blog post's review, since an approved post is what makes
a result research-level (urgent: the news waits for it), and the day's
research -- a session on each active research thread, and posing questions
-- which code adds once a day.

Claude Code does nothing else: it takes the next item (`aftd inbox next`),
does it, and closes it as done or returns it with why. It need not empty the
inbox: an item waits, in the knowledge base (backed up with it), until it is
closed, and one taken and not closed comes back after `LEASE_HOURS`. Memory
records each step (kb/memory.py `record_handed_up`): what is handed up is
open there until it is done -- returned unresolved, it stays open, with why --
so `aftd memory open` lists everything still waiting. Without
Claude Code (`claude_code: false`) nothing is handed up: each caller keeps
its old fallback.
"""

from __future__ import annotations

import json
import os
import time
from dataclasses import dataclass, field
from typing import Any

from .memory import record_handed_up

SCHEMA = """
CREATE TABLE IF NOT EXISTS inbox (
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    kind        TEXT NOT NULL,              -- see KINDS
    ref         TEXT NOT NULL,              -- the entry, node, candidate, post or thread
    title       TEXT NOT NULL DEFAULT '',
    why         TEXT NOT NULL DEFAULT '',   -- why it came up
    tried       TEXT NOT NULL DEFAULT '',   -- what the agents tried
    from_agent  TEXT NOT NULL DEFAULT '',
    urgent      INTEGER NOT NULL DEFAULT 0,
    priority    REAL NOT NULL DEFAULT 0,
    status      TEXT NOT NULL DEFAULT 'open',  -- open | taken | done | returned
    taken_by    TEXT NOT NULL DEFAULT '',
    taken_at    REAL NOT NULL DEFAULT 0,
    note        TEXT NOT NULL DEFAULT '',   -- what was done, or why returned
    created_at  REAL NOT NULL,
    closed_at   REAL NOT NULL DEFAULT 0,
    meta        TEXT NOT NULL DEFAULT '{}'
);
CREATE INDEX IF NOT EXISTS idx_inbox_status ON inbox(status, kind);
"""

# What comes up. Items are worked urgent first (a post's review: the news
# waits for it), then by what each is worth (`worth`), whatever its kind.
# A failed publish (`publish`, urgent) is Claude Code's to repair the same
# evening: on 22, 27 and 28 October the site stopped on its own CI and nobody
# looked until the user did.
KINDS = ("review_post", "state", "prove", "review_question", "thread", "pose", "deep",
         "publish")
DEEP_ROLES = ("statement", "partial")  # the open-problem roles the deep queue takes
LEASE_HOURS = 6.0
# A session may finish an item after its last permitted start time.
SESSION_LEASE_GRACE = 20 * 60


@dataclass
class Item:
    id: int
    kind: str
    ref: str
    title: str = ""
    why: str = ""
    tried: str = ""
    from_agent: str = ""
    urgent: int = 0
    priority: float = 0.0
    status: str = "open"
    taken_by: str = ""
    taken_at: float = 0.0
    note: str = ""
    created_at: float = 0.0
    closed_at: float = 0.0
    meta: dict[str, Any] = field(default_factory=dict)

    @property
    def tag(self) -> str:
        return f"IN-{self.id}"

    def one_line(self) -> str:
        age = (time.time() - self.created_at) / 3600
        return (f"{self.tag} {'URGENT ' if self.urgent else ''}[{self.kind}] {self.ref}"
                f"{': ' + self.title[:100] if self.title else ''}  ({age:.0f}h, from {self.from_agent or '?'})")

    def card(self) -> str:
        lines = [self.one_line()]
        for k in ("why", "tried", "note"):
            if getattr(self, k):
                lines.append(f"  {k}: {getattr(self, k)}")
        return "\n".join(lines)


class Inbox:
    @property
    def conn(self):  # the calling thread's connection (`Store.conn`)
        return self.store.conn

    def __init__(self, store):
        self.store = store
        self.conn.executescript(SCHEMA)
        self.conn.commit()

    def _row(self, row) -> Item:
        d = dict(row)
        d["meta"] = json.loads(d["meta"] or "{}")
        return Item(**d)

    def get(self, ident: int | str) -> Item | None:
        try:
            iid = int(str(ident).upper().removeprefix("IN-"))
        except ValueError:
            return None
        row = self.conn.execute("SELECT * FROM inbox WHERE id=?", (iid,)).fetchone()
        return self._row(row) if row else None

    def pending(self, kind: str, ref: str) -> Item | None:
        """The item for `ref` still open or being worked, if any."""
        row = self.conn.execute(
            "SELECT * FROM inbox WHERE kind=? AND ref=? AND status IN ('open','taken') "
            "ORDER BY id DESC LIMIT 1", (kind, ref)).fetchone()
        return self._row(row) if row else None

    def returned(self, kind: str, ref: str) -> bool:
        """Whether Claude Code has returned an item for `ref` before."""
        return self.conn.execute("SELECT 1 FROM inbox WHERE kind=? AND ref=? AND status='returned'",
                                 (kind, ref)).fetchone() is not None

    def closed_since(self, t0: float, status: str = "returned") -> list[Item]:
        rows = self.conn.execute("SELECT * FROM inbox WHERE status=? AND closed_at >= ? ORDER BY id",
                                 (status, t0)).fetchall()
        return [self._row(r) for r in rows]

    def add(self, kind: str, ref: str, *, why: str, title: str = "", tried: str = "",
            from_agent: str = "", urgent: bool = False, priority: float = 0.0,
            meta: dict[str, Any] | None = None) -> Item:
        """Hand `ref` up. Once: an item already waiting for it is returned as is."""
        assert kind in KINDS, kind
        with self.store.tx() as c:
            # SQLite otherwise waits until INSERT to lock, so two sessions can
            # both see an empty queue for the same campaign.
            if not c.in_transaction:
                c.execute("BEGIN IMMEDIATE")
            old = self.pending(kind, ref)
            if old is not None:
                return old
            iid = c.execute(
                "INSERT INTO inbox (kind,ref,title,why,tried,from_agent,urgent,priority,"
                "created_at,meta) VALUES (?,?,?,?,?,?,?,?,?,?)",
                (kind, ref, title.strip(), why.strip(), tried.strip(), from_agent,
                 int(urgent), priority, time.time(), json.dumps(meta or {}))).lastrowid
        self.store.log("inbox", "handed_up", None, item=iid, kind=kind, ref=ref,
                       from_agent=from_agent, why=why[:300])
        record_handed_up(self.store, item_kind=kind, ref=ref, outcome="open", note=why,
                         tried=tried, agent=from_agent, item=iid)
        return self.get(iid)  # type: ignore[return-value]

    def items(self, status: str | tuple[str, ...] = ("open", "taken")) -> list[Item]:
        """Waiting items, in the order they are worked: urgent first, then by
        what each is worth (`worth`, set as `priority`), then the oldest. A
        lease run out counts as open again."""
        self.release_stale()
        sts = (status,) if isinstance(status, str) else status
        rows = self.conn.execute(
            f"SELECT * FROM inbox WHERE status IN ({','.join('?' * len(sts))})", sts).fetchall()
        items = [self._row(r) for r in rows]
        if any(x.status == "open" for x in items):
            ctx = _WorthContext(self.store)
            for x in items:
                x.priority = worth(self.store, x, ctx)
        return sorted(items, key=lambda x: (-x.urgent, -x.priority, x.created_at))

    def release_stale(self) -> None:
        now = time.time()
        with self.store.tx() as c:
            c.execute("UPDATE inbox SET status='open', taken_by='' WHERE status='taken' "
                      "AND taken_at < ? AND "
                      "COALESCE(CAST(json_extract(meta, '$.lease_until') AS REAL), 0) < ?",
                      (now - LEASE_HOURS * 3600, now))

    def release_left(self, by: str, since: float, session: str = "") -> list[str]:
        """Put back what `by` took at or after `since` and left taken: a session
        that died (Codex "at capacity", 28 October) held its items until the
        lease ran out, a campaign's for six hours. With `session` (its
        AFTD_SESSION_TAG, which `next` records), only that session's: two
        sessions of one agent run at once when `cc_agents` names it twice
        (the user, 2026-11-11). An item taken without a tag counts as its."""
        where = "status='taken' AND taken_by=? AND taken_at >= ?"
        args: tuple = (by, since)
        if session:
            where += " AND coalesce(json_extract(meta,'$.holder'), ?) = ?"
            args += (session, session)
        with self.store.tx() as c:
            rows = c.execute(f"SELECT id FROM inbox WHERE {where}", args).fetchall()
            c.execute(f"UPDATE inbox SET status='open', taken_by='' WHERE {where}", args)
        return [f"IN-{i}" for (i,) in rows]

    def close_settled(self) -> list[Item]:
        """Close the open items settled some other way meanwhile (an agent's
        lane proved the statement, say), so what is counted as waiting is
        what waits. `next` does it on the way too; the hourly check does it
        for all."""
        closed = []
        for it in self.items("open"):
            if why := resolution(self.store, it.kind, it.ref):
                self.close(it, "done", f"settled elsewhere: {why}")
                closed.append(it)
        return closed

    def next(self, by: str, urgent_only: bool = False, agent: str = "claude",
             cfg=None) -> Item | None:
        """Take the first open item (`urgent_only`: only an urgent one). One
        settled meanwhile some other way is closed on the way, not handed out.
        A `deep` item is for Codex (or its stand-in, `works_deep`), which takes
        one before any other item but an urgent one. With `cfg.codex_give_up_stuck`, Codex is not
        handed a stuck proof (`give_up`)."""
        session = os.environ.get("AFTD_SESSION_TAG", "")
        for it in self._takeable(urgent_only, agent, cfg):
            # The session that holds it, for `release_left` ("session" is a
            # campaign item's count).
            meta = {k: v for k, v in it.meta.items() if k not in ("holder", "lease_until")}
            now = time.time()
            if session:
                meta["holder"] = session
                try:
                    end = int(os.environ.get("AFTD_SESSION_END", ""))
                except ValueError:
                    end = 0
                if end > now:
                    meta["lease_until"] = end + SESSION_LEASE_GRACE
            if cfg is not None and it.kind == "deep" and meta.get("campaign") \
                    and not meta.get("harvest"):
                # Its bottleneck statements now: the session is judged by
                # whether Lean settles one (kb/campaign.py `lean_mark`).
                from .campaign import bottleneck_snapshot

                try:
                    meta["bottleneck_at_take"] = bottleneck_snapshot(self.store, cfg, it.ref)
                except Exception:  # noqa: BLE001 -- a missing blueprint never blocks a session
                    pass
            with self.store.tx() as c:
                took = c.execute("UPDATE inbox SET status='taken', taken_by=?, taken_at=?, meta=? "
                                 "WHERE id=? AND status='open'",
                                 (by, now, json.dumps(meta), it.id)).rowcount
            if took:
                return self.get(it.id)
        return None

    def peek(self, urgent_only: bool = False, agent: str = "claude", cfg=None) -> Item | None:
        """The item `next` would hand `agent` now, left open."""
        return next(iter(self._takeable(urgent_only, agent, cfg)), None)

    def _takeable(self, urgent_only: bool, agent: str, cfg=None):
        items = [it for it in self.items("open") if takes(agent, it, cfg)]
        off = _paused(self.store, cfg)
        items = [it for it in items if not (it.kind == "deep" and it.ref in off)]
        deep = works_deep(agent, cfg)
        if deep:
            deep_first = not self._deep_full(cfg)
            # The stand-in has no other session for what the release waits for.
            items.sort(key=lambda it: (not it.urgent,
                                       agent == "codex" or it.kind not in ("publish", "review_post"),
                                       (it.kind == "deep") != deep_first))
        session = os.environ.get("AFTD_SESSION_TAG", "")
        worked_campaigns = set()
        if deep and session:
            rows = self.conn.execute(
                "SELECT ref, meta FROM inbox WHERE kind='deep' AND status='returned'"
            ).fetchall()
            for row in rows:
                meta = json.loads(row["meta"] or "{}")
                if meta.get("campaign") and meta.get("holder") == session:
                    worked_campaigns.add(row["ref"])
        for it in items:
            # A released item is for another session, not the one that just
            # put it back. Other concurrent sessions may still take it.
            if session and (it.meta.get("released_session") == session or
                            session in it.meta.get("released_sessions", [])):
                continue
            # A returned campaign is refilled for the next session, not for
            # the session that just spent its deep-work allowance on it.
            if it.kind == "deep" and it.meta.get("campaign") and it.ref in worked_campaigns:
                continue
            # A deep item counts as urgent for who works them, as in `session_due`: out
            # of its hours a session started for one must be able to take it.
            if urgent_only and not (it.urgent or (deep and it.kind == "deep")):
                continue
            if why := resolution(self.store, it.kind, it.ref):
                self.close(it, "done", f"settled elsewhere: {why}")
                continue
            if give_up(self.store, cfg, it, agent):
                continue
            yield it

    def _deep_full(self, cfg) -> bool:
        """Whether `cfg.codex_deep_parallel` deep items are at work already."""
        cap = cfg.codex_deep_parallel if cfg is not None else 0
        return cap > 0 and self.conn.execute(
            "SELECT count(*) FROM inbox WHERE kind='deep' AND status='taken'").fetchone()[0] >= cap

    def close(self, it: Item, status: str, note: str) -> None:
        """`done`, `returned` with why (back to the agents or left as it is),
        or `threaded`: worked from here on in the research thread the note names."""
        assert status in ("done", "returned", "threaded"), status
        with self.store.tx() as c:
            c.execute("UPDATE inbox SET status=?, note=?, closed_at=? WHERE id=?",
                      (status, note.strip(), time.time(), it.id))
        self.store.log("inbox", status, None, item=it.id, kind=it.kind, ref=it.ref,
                       note=note[:300], model=os.environ.get("AFTD_MODEL", ""))
        # Returned is not resolved: memory keeps it open, with why.
        record_handed_up(self.store, item_kind=it.kind, ref=it.ref,
                         outcome="resolved" if status == "done" else "open",
                         note=f"{status}: {note}", agent=it.taken_by or "Claude Code", item=it.id)

    def assign(self, it: Item, agent: str) -> None:
        """Only `agent` is handed the item from now on. For one the other
        agent cannot work: Claude's safeguards refused IN-1977, on codes over
        finite fields, as cryptography, and each session took it again
        (16-17 December 2026)."""
        with self.store.tx() as c:
            c.execute("UPDATE inbox SET meta=json_set(meta, '$.only', ?) WHERE id=?", (agent, it.id))
        self.store.log("inbox", "assigned", None, item=it.id, kind=it.kind, ref=it.ref, to=agent)

    def reopen(self, it: Item, note: str) -> None:
        """Back in the queue: one taken and not worked, or one returned that
        was never worked. The note joins what was tried, for whoever takes it next."""
        tried = "; ".join(x for x in (it.tried, note.strip()) if x)
        meta = dict(it.meta)
        if it.status == "taken" and (session := os.environ.get("AFTD_SESSION_TAG")):
            # Several live sessions may each release the same item. Preserve
            # every exclusion so they cannot hand it back to one another.
            released = set(meta.get("released_sessions", []))
            if old := meta.pop("released_session", None):
                released.add(old)
            released.add(session)
            meta["released_sessions"] = sorted(released)
        with self.store.tx() as c:
            c.execute("UPDATE inbox SET status='open', taken_by='', taken_at=0, closed_at=0, "
                      "note='', tried=?, meta=? WHERE id=?", (tried, json.dumps(meta), it.id))
        self.store.log("inbox", "reopened", None, item=it.id, kind=it.kind, ref=it.ref,
                       note=note[:300])
        record_handed_up(self.store, item_kind=it.kind, ref=it.ref, outcome="open",
                         note=f"reopened: {note}", agent="Claude Code", item=it.id)


class _WorthContext:
    """What `worth` needs about the open-problem list, read once per listing."""

    def __init__(self, store):
        from .open_problems import OpenProblems
        from .research import problem_links

        problems = OpenProblems(store)
        self.links = problem_links(problems)
        self.interest = {p.ref: p.interest for p in problems.all()}


# The day's questions, on the scale of `priority.VALUE`: about a partial result.
POSE_WORTH = 1.5


def worth(store, it: Item, ctx: _WorthContext | None = None) -> float:
    """What doing the item is worth, on one scale for every kind -- that of
    `priority.goal_value`, a list entry's main statement 3 at interest 3:

    - prove: the statement's own value (`goal_value`);
    - state: the entry's (an open problem's statement, a paper result's
      `paper_result` value) by its interest, times its tractability / 3;
    - thread: its goal's value -- a thread is worked toward a list entry;
    - review_question: a list entry's value times the Referee's score / 5;
    - pose: POSE_WORTH;
    - a campaign's deep item (`codex_campaign`): CAMPAIGN_WORTH less its sessions so
      far, above all others but a sprint;
    - a sprint's deep item (kb/screen.py): its priority, SPRINT_WORTH plus the
      screen's score (2026-11-19: ranked by goal value, three sprints waited
      behind two campaign sessions).
    A review of a post is urgent and comes first anyway."""
    from .priority import VALUE, goal_value

    if it.meta.get("campaign"):  # the campaigns take turns: the one with fewest sessions first
        return CAMPAIGN_WORTH - it.meta.get("session", 0)
    if it.meta.get("sprint"):  # a screen's hit (kb/screen.py): its priority, above the campaigns
        return float(it.priority)
    ctx = ctx or _WorthContext(store)
    if it.kind in ("prove", "deep"):
        n = store.by_name(it.ref)
        return goal_value(n, ctx.links, ctx.interest) if n else VALUE["other"]
    if it.kind == "state":
        if it.ref.startswith("PR-"):
            from .paper_results import PaperResults
            r = PaperResults(store).get(it.ref)
            return VALUE["paper_result"] * (r.interest / 3) * (r.tractability / 3) if r else 1.0
        from .open_problems import OpenProblems
        p = OpenProblems(store).get(it.ref)
        return VALUE["statement"] * (p.interest / 3) * (p.tractability / 3) if p else 1.0
    if it.kind == "thread":
        from .threads import Threads
        t = Threads(store).get(it.ref)
        n = store.by_name(t.goal) if t is not None else None
        return goal_value(n, ctx.links, ctx.interest) if n else VALUE["statement"]
    if it.kind == "review_question":
        from .candidates import Candidates
        c = Candidates(store).get(it.ref)
        score = float(((c.meta.get("review") or {}).get("score") or 3) if c else 3)
        return VALUE["statement"] * score / 5
    if it.kind == "pose":
        return POSE_WORTH
    return 0.0


def resolution(store, kind: str, ref: str) -> str:
    """How the thing an item asks for got settled without it, or "": a
    statement proved or refuted, an entry stated, a question decided."""
    if kind in ("prove", "deep"):
        n = store.by_name(ref)
        if n is not None and n.status in ("proved", "rejected"):
            return "proved" if n.status == "proved" else "refuted or retired"
        if n is not None and (name := n.meta.get("disproved_by")):
            refutation = store.by_name(name)
            if refutation is not None and refutation.status == "proved":
                return f"refuted by {name}"
    elif kind == "state":
        if ref.startswith("PR-"):
            from .paper_results import PaperResults
            res = PaperResults(store)
            r = res.get(ref)
            if r is not None and res.effective_status(r) != "open":
                return f"{res.effective_status(r)} as {r.node}" if r.node else res.effective_status(r)
        else:
            from .open_problems import OpenProblems
            ops = OpenProblems(store)
            p = ops.get(ref)
            if p is not None and ops.has_statement(p):
                return "stated"
    elif kind == "review_question":
        from .candidates import Candidates
        c = Candidates(store).get(ref)
        if c is not None and c.status != "pending":
            return f"{c.status}: {c.note}"
    return ""


def in_hours(spec: str, now: float | None = None) -> bool:
    """Whether local time `now` falls in `spec`: "always", or "HH:MM-HH:MM"
    (past midnight when the end is earlier than the start)."""
    if spec.strip().lower() == "always":
        return True
    lo, hi = (x.strip() for x in spec.split("-"))
    t = time.localtime(now if now is not None else time.time())
    cur = t.tm_hour * 60 + t.tm_min
    a, b = (int(x.split(":")[0]) * 60 + int(x.split(":")[1]) for x in (lo, hi))
    return a <= cur < b if a <= b else (cur >= a or cur < b)


def _paused(store, cfg) -> set[str]:
    """The long campaigns waiting their turn (kb/campaign.py `paused`)."""
    if cfg is None or not cfg.codex_campaign:
        return set()
    from .campaign import paused
    return paused(store, cfg)


def codex_behind(it: Item, cfg, now: float | None = None) -> bool:
    """Whether Codex will not do `it` in time: it is at its usage limit, or the
    item has waited `cfg.claude_review_after_hours` (its sessions all on deep
    items, or failing). The limit's mark (scripts/inbox_cc.sh) keeps Codex off
    for an hour and is renewed by the next try: 90 minutes spans the gap."""
    now = time.time() if now is None else now
    if now - it.created_at >= cfg.claude_review_after_hours * 3600:
        return True
    try:
        return now - (cfg.log_dir / ".inbox-cc.limited.codex").stat().st_mtime < 90 * 60
    except OSError:
        return False


def works_deep(agent: str, cfg=None) -> bool:
    """Whether `agent` works the deep items: Codex, and Claude Code while it
    stands in for it (`cfg.claude_deep`)."""
    return agent == "codex" or agent == "claude" and cfg is not None and cfg.claude_deep


def takes(agent: str, it: Item, cfg=None) -> bool:
    """Whether `agent` may take the item: one assigned (`Inbox.assign`) is
    that agent's alone; a `deep` item is for who works them (`works_deep`), and
    a question to review is not for Codex, which raises them (the proposing
    lane): no agent reviews its own questions. With `cfg.claude_checks_only`
    Claude Code takes only what is assigned to it, what Codex may not take, and
    the reviews Codex does not get to (`codex_behind`): the release waits for
    them. Not so while it stands in for Codex (`cfg.claude_deep`)."""
    if it.meta.get("only") and it.meta["only"] != agent:
        return False
    if agent == "claude" and cfg is not None and cfg.claude_checks_only \
            and not cfg.claude_deep and it.meta.get("only") != "claude":
        return it.kind in ("publish", "review_question") or \
            it.kind == "review_post" and codex_behind(it, cfg)
    if it.kind == "deep":
        return works_deep(agent, cfg)
    if it.kind == "publish":
        return agent == "claude"
    return not (it.kind == "review_question" and agent == "codex")


def attempts_since(store, t0: float, agent: str | None = None) -> int:
    """What the frontier agent of this session recorded since `t0`: Lean
    submissions (`aftd add`), computations (`aftd compute`), retirements --
    rows of `attempts` under its operator name (cli.py OPERATOR)."""
    agent = agent or f"operator:{os.environ.get('AFTD_AGENT', '') or 'claude'}"
    return store.conn.execute("SELECT count(*) FROM attempts WHERE agent=? AND ts>=?",
                              (agent, t0)).fetchone()[0]


def stats(store, since: float, log_dir=None) -> list[dict]:
    """Per frontier agent, model and kind, the items its sessions closed since
    `since`: done, returned, threaded; how many were returned with nothing
    tried (no row of `attempts` while it was held); minutes held (median).
    The model is the one `Inbox.close` recorded, or else the one in the header
    of the session that held it (logs/inbox-cc-<day>.log)."""
    import glob
    import re
    from pathlib import Path

    heads: list[tuple[float, str, str]] = []  # (start, agent, model)
    for f in sorted(glob.glob(str(Path(log_dir or "logs") / "inbox-cc-*.log"))):
        for m in re.finditer(r"^=== (\S+ \S+) (Codex|Claude Code) session \d+ \(([^)]+)\):",
                             Path(f).read_text(errors="replace"), re.M):
            try:
                heads.append((time.mktime(time.strptime(m[1], "%Y-%m-%d %H:%M:%S")), m[2], m[3]))
            except ValueError:
                pass
    heads.sort()
    models = {}
    for (payload,) in store.conn.execute("SELECT payload FROM events WHERE agent='inbox' "
                                         "AND ts>=? AND payload LIKE '%\"model\"%'", (since,)):
        d = json.loads(payload or "{}")
        if d.get("model"):
            models[d.get("item")] = d["model"]
    rows = store.conn.execute("SELECT id, kind, status, taken_by, taken_at, closed_at FROM inbox "
                              "WHERE closed_at>=? AND taken_at>0 AND taken_by!='' "
                              "AND status IN ('done','returned','threaded')", (since,)).fetchall()
    out: dict[tuple, dict] = {}
    for iid, kind, status, by, t0, t1 in rows:
        model = models.get(iid) or next((m for t, a, m in reversed(heads)
                                         if a == by and t <= t0), "?")
        key = (by, model, kind)
        r = out.setdefault(key, {"by": by, "model": model, "kind": kind, "done": 0,
                                 "returned": 0, "threaded": 0, "untried": 0, "minutes": []})
        r[status] += 1
        agent = "operator:" + ("codex" if by == "Codex" else "claude")
        if status == "returned" and not store.conn.execute(
                "SELECT 1 FROM attempts WHERE agent=? AND ts BETWEEN ? AND ? LIMIT 1",
                (agent, t0, t1)).fetchone():
            r["untried"] += 1
        r["minutes"].append(round((t1 - t0) / 60, 1))
    for r in out.values():
        m = sorted(r.pop("minutes"))
        r["median_minutes"] = m[len(m) // 2] if m else 0
    return sorted(out.values(), key=lambda r: (r["by"], r["model"], r["kind"]))


def stuck_proof(store, cfg, it: Item | None) -> bool:
    """Whether `it` is a proof the agents are stuck on: a statement to prove
    (`prove`, `deep`) whose proving lane gave up (status `stuck`), or a
    campaign's item never: a campaign goal is an open problem the proving
    lane parks as `stuck`, and `campaign_fill` queues it only while the
    campaign still runs (kb/campaign.py `stalled`)."""
    if it is None or it.kind not in ("prove", "deep"):
        return False
    if it.meta.get("campaign"):
        return False
    n = store.by_name(it.ref)
    return n is not None and n.status == "stuck"


def give_up(store, cfg, it: Item, agent: str) -> bool:
    """Whether Codex gives `it` up (`cfg.codex_give_up_stuck`): a stuck proof.
    A deep item, Codex's alone, is returned unworked; a `prove` item stays
    open for Claude Code."""
    if agent != "codex" or cfg is None or not cfg.codex_give_up_stuck \
            or not stuck_proof(store, cfg, it):
        return False
    if it.kind == "deep":
        it.taken_by = "Codex"
        Inbox(store).close(it, "returned", "given up unworked: the agents are stuck on it "
                                           "(codex_give_up_stuck)")
    return True


def codex_model(store, cfg) -> str:
    """The model for the Codex session about to start: `codex_stuck_model` when
    the item it will take first is a stuck proof (`stuck_proof`), `codex_model`
    otherwise (the user, 2026-10-29: "只在证明stuck的时候用astra 其他的时候都还是sol");
    `codex_campaign_model` when it is a campaign's."""
    if not (cfg.codex_campaign_model or cfg.codex_stuck_model and not cfg.codex_give_up_stuck):
        return cfg.codex_model
    it = Inbox(store).peek(urgent_only=not in_hours(agent_hours(cfg, "codex")), agent="codex",
                          cfg=cfg)
    if cfg.codex_campaign_model and it is not None and (it.meta or {}).get("campaign"):
        return cfg.codex_campaign_model
    if cfg.codex_stuck_model and not cfg.codex_give_up_stuck and stuck_proof(store, cfg, it):
        return cfg.codex_stuck_model
    return cfg.codex_model


def agent_hours(cfg, agent: str = "claude") -> str:
    """The hours a frontier agent works the whole inbox: `codex_hours` for
    Codex, which has a quota of its own, `cc_hours` for Claude Code."""
    return cfg.codex_hours if agent == "codex" else cfg.cc_hours


def session_due(inbox: Inbox, cfg, now: float | None = None, busy: int = 0,
                agent: str = "claude") -> str:
    """Why one more session of `agent` should start now, with `busy`
    sessions running, or "": the first for `cfg.cc_start_backlog` items
    waiting (in the agent's hours), or for an urgent one at any hour; another only
    for a backlog --
    `cfg.cc_parallel_backlog` items waiting per session running -- or for
    more urgent items than sessions running, up to `cfg.cc_parallel`."""
    if not cfg.claude_code or busy >= cfg.cc_parallel:
        return ""
    off = _paused(inbox.store, cfg)
    items = [it for it in inbox.items("open") if not resolution(inbox.store, it.kind, it.ref)
             and takes(agent, it, cfg) and not (it.kind == "deep" and it.ref in off)]
    # A deep item counts as urgent for who works them.
    urgent = [it for it in items if it.urgent or it.kind == "deep"]
    hours = agent_hours(cfg, agent)
    if not in_hours(hours, now):
        items = urgent
    if not items or (not busy and not urgent and len(items) < cfg.cc_start_backlog):
        return ""
    if busy and len(urgent) <= busy and len(items) < busy * cfg.cc_parallel_backlog:
        return ""
    if urgent:
        return f"{len(urgent)} urgent item(s), {busy} session(s) running"
    return f"{len(items)} item(s) waiting, {busy} session(s) running, in its hours ({hours})"


def deep_fill(store, cfg, now: float | None = None) -> list[str]:
    """Keep `cfg.codex_deep_open` deep items waiting for Codex: the main
    statements of open problems parked out of the agents' reach (and partial
    cases parked alike), most valuable first -- the statement's value times
    its problem's tractability / 3, as for stating it. A statement comes back
    `cfg.codex_deep_retry_days` after its last deep session, and not after
    `cfg.codex_deep_sessions` of them: an item no session took does not count.
    Returns the names added."""
    if not cfg.claude_code or not any(works_deep(a, cfg) for a in cfg.cc_agents or []):
        return []
    from .open_problems import OpenProblems
    from .priority import goal_value

    now = time.time() if now is None else now
    inbox = Inbox(store)
    from .campaign import adopt
    adopt(store, cfg, now)
    added = campaign_fill(store, cfg, inbox)
    room = cfg.codex_deep_open - sum(1 for it in inbox.items()
                                     if it.kind == "deep" and not it.meta.get("campaign"))
    if room <= 0:
        return []
    past: dict[str, tuple[int, float]] = {}
    for ref, n, last in store.conn.execute(
            "SELECT ref, count(*), max(closed_at) FROM inbox WHERE kind='deep' "
            "AND status NOT IN ('open','taken') AND taken_at > 0 GROUP BY ref"):
        past[ref] = (n, last or 0.0)
    ctx = _WorthContext(store)
    ops = OpenProblems(store)
    pool = []
    for row in store.conn.execute(
            "SELECT name FROM nodes WHERE status='stuck' AND depth=0 "
            "AND json_extract(meta,'$.parked') AND json_extract(meta,'$.open_problem_role') IN "
            f"({','.join('?' * len(DEEP_ROLES))})", DEEP_ROLES):
        n = store.by_name(row[0])
        if resolution(store, "deep", n.name):
            continue
        k, last = past.get(n.name, (0, 0.0))
        if k >= cfg.codex_deep_sessions or now - last < cfg.codex_deep_retry_days * 86400:
            continue
        op = ops.get(f"OP-{n.meta['open_problem_id']}") if n.meta.get("open_problem_id") else None
        tract = op.tractability if op is not None else 3
        pool.append((goal_value(n, ctx.links, ctx.interest) * tract / 3, n))
    # The follow-ups of AFTD's results (kb/followup.py): no longer campaigns
    # (kb/campaign.py `adoptable`), deep sessions like the parked statements,
    # those of a top result first. Never one a campaign took, or one queued.
    from .campaign import goal_blocked, tried
    from .followup import followup_picks
    queued = {it.ref for it in inbox.items() if it.kind == "deep"}
    camp, fu = tried(cfg), {}
    queued |= {n.name for _, n in pool}
    for r in followup_picks(cfg):
        n = store.by_name(r["name"])
        if (n is None or r["name"] in camp or r["name"] in queued or r["name"] in fu
                or goal_blocked(n) or resolution(store, "deep", n.name)):
            continue
        k, last = past.get(n.name, (0, 0.0))
        if k >= cfg.codex_deep_sessions or now - last < cfg.codex_deep_retry_days * 86400:
            continue
        fu[n.name] = r
        pool.append((goal_value(n, ctx.links, ctx.interest) * (1.5 if r["from_tier"] == "top" else 1.0), n))
    pool.sort(key=lambda x: -x[0])
    for value, n in pool[:room]:
        k = past.get(n.name, (0, 0.0))[0]
        if n.name in fu:
            why = (f"a follow-up of AFTD's {fu[n.name]['from_tier']} result ({fu[n.name]['_src']}: "
                   f"its route and first step): Codex's deep session {k + 1} of at most "
                   f"{cfg.codex_deep_sessions}")
        else:
            why = (f"an open problem's main statement, parked out of the agents' reach: "
                   f"Codex's deep session {k + 1} of at most {cfg.codex_deep_sessions}")
        inbox.add("deep", n.name, title=n.informal[:200], from_agent="daily", priority=value,
                  why=why, tried=(n.last_error or "")[:1000])
        added.append(n.name)
    return added


CAMPAIGN_WORTH = 1e9
CAMPAIGN_WHY = (
    "a long campaign (`codex_campaign`): aim for the result that settles the question in "
    "general -- a structural proof for every case, not the next case alone -- and work it "
    "across sessions; each one starts from the last one's note. Check the literature on the "
    "web first and before claiming anything new: what is known, by whom, and how close.")
CAMPAIGN_HARVEST = (
    "a long campaign's last session (`campaign_harvest`): it ends, {why}, after {k} session(s). "
    "Take no new route. Finish what its sessions left part-done -- the blueprint {path} "
    "(Route, Next) and the last notes: lemmas checked only in scratch Lean through the offline "
    "build, computed counterexamples stated and refuted in Lean -- then record what is new "
    "beyond the literature as research-level (scripts/codex_deep.md, \"A harvest item\"). "
    "Close it with `return`, the note listing what was finished and marked.")
CAMPAIGN_BLUEPRINT = (
    " Its blueprint is {path}: read it first and leave it current (scripts/codex_deep.md"
    ", \"A campaign item\"){missing}.")


def campaign_fill(store, cfg, inbox: "Inbox") -> list[str]:
    """A deep item waiting for each statement of `cfg.codex_campaign` not yet
    settled, ahead of the other deep items and outside their limits; none
    for a long campaign waiting its turn (kb/campaign.py `paused`)."""
    added = []
    off = _paused(store, cfg)
    for name in cfg.codex_campaign or []:
        n = store.by_name(name)
        if n is None or name in off or resolution(store, "deep", name):
            continue
        if inbox.pending("deep", name) is not None:
            continue
        from .campaign import BLUEPRINT_DIR, blueprint_path, campaigns, given_up, harvest_due, stalled
        c = next(x for x in campaigns(store, cfg) if x.name == name)
        if given_up(c, cfg):
            continue
        k = c.sessions
        if harvest_due(c, cfg):
            inbox.add("deep", name, title=n.informal[:200], from_agent="daily",
                      priority=CAMPAIGN_WORTH, meta={"campaign": True, "harvest": True, "session": k},
                      why=CAMPAIGN_HARVEST.format(why=stalled(c, cfg), k=k,
                                                  path=f"{BLUEPRINT_DIR}/{name}.md"))
            added.append(name)
            continue
        missing = "" if blueprint_path(cfg, name).exists() else \
            "; there is none yet: write it first, from the notes and the knowledge base"
        inbox.add("deep", name, title=n.informal[:200], from_agent="daily",
                  priority=CAMPAIGN_WORTH - k, meta={"campaign": True, "session": k},
                  urgent=name in cfg.campaign_keep,
                  why=f"{CAMPAIGN_WHY} Session {k + 1}."
                      + CAMPAIGN_BLUEPRINT.format(path=f"{BLUEPRINT_DIR}/{name}.md", missing=missing),
                  tried=(n.last_error or "")[:1000])
        added.append(name)
    return added


def retry_unsolved(store, cfg, now: float | None = None,
                   log=lambda m: None) -> list[str]:
    """Back to the agents, `cfg.retry_per_day` at a time, most valuable first:
    what they gave up on at least `cfg.retry_days` ago and nobody has settled
    since -- an open problem's statement parked out of reach, a list entry or
    paper result no statement survived for or declared unformalizable --
    whether or not Claude Code had it and returned it. By then the library
    holds more lemmas and the models may be better. The retry is the agents'
    alone: one that fails waits for the next, and is handed up to Claude
    Code only if it never was. Returns the refs sent back."""
    if not (cfg.retry_days and cfg.retry_per_day):
        return []
    from .open_problems import OpenProblems
    from .paper_results import PaperResults

    now = time.time() if now is None else now
    due = now - cfg.retry_days * 86400
    inbox, ctx = Inbox(store), _WorthContext(store)
    floor = cfg.daily_formalize_min_tractability
    cands = []
    for n in store.nodes(status=["stuck"]):
        last = max(float(n.meta.get("parked_at") or n.updated_at),
                   float(n.meta.get("retried_at") or 0))
        if (n.meta.get("parked") and last <= due and inbox.pending("prove", n.name) is None
                and not resolution(store, "prove", n.name)):
            cands.append((worth(store, Item(0, "prove", n.name), ctx), "prove", n))
    problems, results = OpenProblems(store), PaperResults(store)
    entries = [(p, problems) for p in problems.all(status=["open", "formalized"])
               if not problems.has_statement(p)]
    entries += [(r, results) for r in results.all(status="open")
                if results.effective_status(r) == "open"]
    for e, table in entries:
        gave_up = e.meta.get("unformalizable") or int(e.meta.get("formalize_tries", 0)) >= 2
        last = max(e.updated_at, float(e.meta.get("retried_at") or 0))
        if (gave_up and e.tractability >= floor and last <= due
                and inbox.pending("state", e.ref) is None):
            cands.append((worth(store, Item(0, "state", e.ref), ctx), "state", (e, table)))
    cands.sort(key=lambda c: -c[0])
    sent = []
    for _, kind, x in cands[: cfg.retry_per_day]:
        if kind == "prove":
            store.update(x.id, status="stated", meta=dict(
                x.meta, parked=False, decompositions=0, assigned_prover="agents",
                retried=int(x.meta.get("retried", 0)) + 1, retried_at=now))
            ref = x.name
        else:
            e, table = x
            table.update_meta(e.id, unformalizable=False, formalize_tries=0,
                              retried=int(e.meta.get("retried", 0)) + 1, retried_at=now)
            ref = e.ref
        store.log("daily", "retry", None, kind=kind, ref=ref)
        log(f"daily: {ref} back to the agents for a retry ({kind})")
        sent.append(ref)
    return sent


def unsolved_report(store, cfg, since: float) -> tuple[list[str], str]:
    """What Claude Code returned since `since`, what went back to the agents
    for a retry, and how much memory holds open: the lines of
    `logs/unsolved-<day>.md`, and a one-line summary."""
    from .memory import Memory

    back = Inbox(store).closed_since(since)
    retried = [json.loads(p) for (p,) in store.conn.execute(
        "SELECT payload FROM events WHERE agent='daily' AND kind='retry' AND ts >= ? ORDER BY id",
        (since,))]
    still = Memory(cfg, store).open_items()
    lines = [f"## Returned by Claude Code ({len(back)})", ""]
    for it in back:
        lines += [f"### {it.tag} [{it.kind}] {it.ref}" + (f": {it.title}" if it.title else ""),
                  f"- handed up because: {it.why}"]
        if it.tried:
            lines.append(f"- the agents tried: {it.tried[:600]}")
        lines += [f"- Claude Code: {it.note}", ""]
    if not back:
        lines += ["None.", ""]
    lines += [f"## Back to the agents for a retry ({len(retried)})", ""]
    lines += [f"- {d.get('ref')} ({d.get('kind')})" for d in retried] or ["None."]
    lines += ["", f"## Handed up and still open: {len(still)} (`aftd memory open` lists them)", ""]
    summary = (f"Claude Code returned {len(back)} item(s), {len(retried)} went back to the "
               f"agents for a retry, {len(still)} handed up still open")
    return lines, summary
