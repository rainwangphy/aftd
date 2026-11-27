"""Long-term memory: what was tried, what failed, and what may be tried again.

The knowledge base used to remember a failure as one overwritten `last_error`.
The third attempt at a theorem saw the second one's Lean error and nothing of
what the first had tried; a statement retired as false came back the next week
as `foo_v2`; a retired name could be resubmitted unchanged. This module is the
missing memory, in three parts:

  attempts          every attempt at a statement -- prove, decompose, triage,
                    retire -- with the approach the agent says it took, where
                    it got stuck and which lemmas it wanted. Append-only.
  statement_memory  the verdict on a *mathematical statement*, keyed by its
                    fingerprint (`lean/source.py`), so it applies whatever
                    the statement is called and however its variables are
                    named: disproved, vacuous, out of reach...
  check()           the mechanical gate `KnowledgeBase.add_declaration` runs
                    before any model call. A final verdict refuses the
                    statement outright; a conditional one (out of reach,
                    say) refuses it until something has changed -- the
                    knowledge base proved what it was missing, a stronger
                    prover takes it on, a maintainer lifts it.

As everywhere else here, control is deterministic and the models supply only
judgement: whether a statement may be tried again is decided by rules over
recorded facts, not by asking a model to "avoid repeating itself".
"""

from __future__ import annotations

import json
import re
import time
from dataclasses import dataclass
from typing import Any, Callable, Iterable, Sequence

from ..lean.source import DEFINITION_KINDS, _binder_region, canonical_statement, statement_fingerprint
from .store import Node, Store

# Never tried again automatically: the statement itself is the problem.
FINAL = frozenset({"disproved", "vacuous", "ill_formed", "unfaithful", "trivial", "duplicate_of"})
# Tried again once something has changed (see `retry_condition`).
CONDITIONAL = frozenset({"out_of_reach", "unformalizable", "false_claimed", "rejected"})
VERDICTS = FINAL | CONDITIONAL
# A statement that was later proved: kept for its history, blocks nothing.
SETTLED = "settled"

VERDICT_TEXT = {
    "disproved": "its negation was proved in Lean",
    "vacuous": "it is vacuous (its hypotheses cannot hold together)",
    "ill_formed": "it is ill-formed",
    "unfaithful": "it does not faithfully state its source",
    "trivial": "automation closes it outright -- it is not a result",
    "duplicate_of": "it duplicates an existing result",
    "false_claimed": "it was reported false (not yet confirmed in Lean)",
    "out_of_reach": "it was retired as out of reach after its decomposition budget",
    "unformalizable": "it could not be formalized with what exists",
    "rejected": "triage refused it (unfaithful or not worth proving)",
}

# Who failed. A verdict reached by the agents' Prover does not bind a stronger
# prover: Claude Code taking a statement over is a legitimate retry.
STRENGTH = {"agents": 0, "claude": 1}

# What a manager's or prover's reason for refusing a statement says, as a
# verdict. Only for free-text reasons (and the backfill); the agents that can
# say it directly do.
_REASON_VERDICTS = (
    (re.compile(r"offline build|dependency cycle|did not run", re.I), ""),
    (re.compile(r"retired after \d+ decomposition|out of reach|unreachable", re.I), "out_of_reach"),
    (re.compile(r"negation .*proved|disproved|refuted in lean", re.I), "disproved"),
    (re.compile(r"duplicat|already (?:in|exists)|restat", re.I), "duplicate_of"),
    (re.compile(r"vacuous", re.I), "vacuous"),
    (re.compile(r"trivial|simp-closable|immediate", re.I), "trivial"),
    (re.compile(r"\bfalse\b|counterexample|counter-example", re.I), "false_claimed"),
    (re.compile(r"ill[- _]formed|does not elaborate", re.I), "ill_formed"),
    (re.compile(r"unformalizable|cannot be formalized", re.I), "unformalizable"),
)


def classify_reason(reason: str) -> str:
    """The verdict a free-text rejection reason amounts to; '' for none.

    '' means the failure says nothing about the mathematics (an offline build
    that broke, a cycle in the graph), so nothing is remembered against the
    statement.
    """
    for rx, verdict in _REASON_VERDICTS:
        if rx.search(reason or ""):
            return verdict
    return "rejected"


@dataclass
class Gate:
    """What memory says about a statement on its way in."""

    fingerprint: str
    verdict: str
    allowed: bool
    reason: str


def _tokens(text: str) -> set[str]:
    return {t.lower() for t in re.findall(r"[^\W\d][\w']{2,}", text or "")}


def _similarity(a: set[str], b: set[str]) -> float:
    if not a or not b:
        return 0.0
    return len(a & b) / len(a | b)


def _one_line(text: str, n: int = 160) -> str:
    text = " ".join((text or "").split())
    return text if len(text) <= n else text[: n - 1] + "…"


# What was handed up to Claude Code (inbox.py) and what came of it, as
# attempts of kind `handed_up`: "open" when handed up, "open" again when
# Claude Code returns it unresolved, "resolved" when it is done. So memory
# holds everything still waiting, however long the inbox grows.
HANDED_UP = "handed_up"


def record_handed_up(store: Store, *, item_kind: str, ref: str, outcome: str, note: str,
                     tried: str = "", agent: str = "", item: int = 0) -> None:
    """One line of the record above, written by the inbox itself."""
    node = store.by_name(ref) if item_kind in ("prove", "deep") else None
    with store.tx() as c:
        c.execute(
            "INSERT INTO attempts (ts, node_id, name, agent, kind, outcome, approach,"
            " error_excerpt, meta) VALUES (?,?,?,?,?,?,?,?,?)",
            (time.time(), node.id if node else None, ref, agent, HANDED_UP, outcome,
             (note or "").strip()[:4000], (tried or "").strip()[:2000],
             json.dumps({"item_kind": item_kind, "item": item,
                         **({"topic": node.topic} if node else {})})))


class Memory:
    @property
    def conn(self):  # the calling thread's connection (`Store.conn`)
        return self.store.conn

    def __init__(self, cfg, store: Store):
        self.cfg = cfg
        self.store = store
        self._fill_node_fingerprints()

    # -------------------------------------------------------- fingerprints
    @staticmethod
    def fingerprint_of(kind: str, statement: str, body: str = "") -> str:
        return statement_fingerprint(kind, statement, body)

    def node_fp(self, node: Node) -> str:
        return node.meta.get("fingerprint") or self.fingerprint_of(
            node.kind, node.statement, node.proof if node.kind in DEFINITION_KINDS else ""
        )

    def _fill_node_fingerprints(self) -> None:
        """Give nodes current fingerprints and carry older memory along.

        Written straight to the row rather than through `Store.update`, which
        would bump `updated_at` -- and the daily report reads that as "worked
        on today. Version 2 stops treating ascriptions inside binder types as
        binders. Re-key verdicts and attempts as well as nodes, so that fixing
        a false duplicate does not let a real duplicate evade memory.
        """
        with self.store.tx() as c:
            # Read and write under the same lock: another lane may otherwise
            # update a node's metadata between our read and the migration.
            if not c.in_transaction:
                c.execute("BEGIN IMMEDIATE")
            rows = c.execute(
                "SELECT * FROM nodes WHERE COALESCE(json_extract(meta, '$.fingerprint_version'), 0) < 2"
            ).fetchall()
            verdicts = c.execute("SELECT * FROM statement_memory").fetchall()
            for r in rows:
                n = Node.from_row(r)
                meta = dict(n.meta)
                old = meta.get("fingerprint", "")
                new = self.fingerprint_of(n.kind, n.statement,
                                          n.proof if n.kind in DEFINITION_KINDS else "")
                meta["fingerprint"] = new
                meta["fingerprint_version"] = 2
                c.execute("UPDATE nodes SET meta=? WHERE id=?", (json.dumps(meta), n.id))
                if old and old != new:
                    c.execute("UPDATE attempts SET fingerprint=? WHERE fingerprint=? AND "
                              "(node_id=? OR (node_id IS NULL AND name=?))",
                              (new, old, n.id, n.name))
            for r in verdicts:
                old, kind, statement = r["fingerprint"], r["kind"], r["statement"]
                body = ""
                if kind in DEFINITION_KINDS:
                    # A definition's body participates in its fingerprint.
                    # It is not stored in statement_memory, but its node has it.
                    node = c.execute("SELECT proof FROM nodes WHERE kind=? AND statement=? "
                                     "LIMIT 1", (kind, statement)).fetchone()
                    if node is None:
                        # With an explicit result type, the stored canonical
                        # prefix tells us whether the binder-region change
                        # affected this definition. An unaffected verdict can
                        # keep its fingerprint without recovering its body.
                        if (_binder_region(statement) != statement and
                                r["canonical"].startswith(canonical_statement(statement))):
                            continue
                        raise RuntimeError("cannot migrate a definition verdict without its body")
                    body = node["proof"]
                new = self.fingerprint_of(kind, statement, body)
                if old == new:
                    continue
                if c.execute("SELECT 1 FROM statement_memory WHERE fingerprint=?", (new,)).fetchone():
                    raise RuntimeError("cannot migrate colliding statement-memory fingerprints")
                c.execute("UPDATE statement_memory SET fingerprint=?, canonical=? WHERE fingerprint=?",
                          (new, canonical_statement(statement, body), old))
                c.execute("UPDATE attempts SET fingerprint=? WHERE fingerprint=?", (new, old))
                c.execute("UPDATE nodes SET meta=json_set(meta, '$.retry_of', ?) "
                          "WHERE json_extract(meta, '$.retry_of')=?", (new, old))

    def live_duplicate(self, fingerprint: str, elab_fp: str = "") -> Node | None:
        """A node not retired whose statement is this one."""
        return next(iter(self.live_duplicates(fingerprint, elab_fp)), None)

    def live_duplicates(self, fingerprint: str, elab_fp: str = "") -> list[Node]:
        """All live fingerprint matches, including possible elaboration collisions."""
        rows = self.conn.execute(
            "SELECT * FROM nodes WHERE status != 'rejected' AND ("
            " json_extract(meta, '$.fingerprint') = ?"
            " OR (? != '' AND json_extract(meta, '$.elab_fp') = ?))",
            (fingerprint, elab_fp, elab_fp),
        ).fetchall()
        return [Node.from_row(row) for row in rows]

    # ------------------------------------------------------------ attempts
    def record_attempt(
        self,
        *,
        kind: str,
        outcome: str,
        node: Node | None = None,
        name: str = "",
        fingerprint: str = "",
        agent: str = "",
        model: str = "",
        effort: str = "",
        channel: str = "",
        failure_class: str = "",
        approach: str = "",
        error_excerpt: str = "",
        lemmas_wanted: Iterable[str] = (),
        turns: int = 0,
        elapsed: float = 0.0,
        cost_usd: float = 0.0,
        meta: dict[str, Any] | None = None,
    ) -> int:
        if node is not None:
            name = name or node.name
            fingerprint = fingerprint or self.node_fp(node)
        with self.store.tx() as c:
            cur = c.execute(
                "INSERT INTO attempts (ts, node_id, name, fingerprint, agent, model, effort,"
                " kind, channel, outcome, failure_class, approach, error_excerpt,"
                " lemmas_wanted, turns, elapsed, cost_usd, meta)"
                " VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (
                    time.time(),
                    node.id if node is not None else None,
                    name,
                    fingerprint,
                    agent,
                    model,
                    effort,
                    kind,
                    channel,
                    outcome,
                    failure_class,
                    (approach or "").strip()[:4000],
                    (error_excerpt or "").strip()[:2000],
                    json.dumps([x for x in lemmas_wanted if x]),
                    int(turns or 0),
                    float(elapsed or 0.0),
                    float(cost_usd or 0.0),
                    json.dumps(meta or {}, default=str),
                ),
            )
            return int(cur.lastrowid)

    def attempts(
        self, *, fingerprint: str = "", node_id: str = "", kinds: Sequence[str] = ()
    ) -> list[dict[str, Any]]:
        """Attempts at a statement (by fingerprint) or at a node, oldest first."""
        q, args = "SELECT * FROM attempts WHERE (0", []
        if fingerprint:
            q += " OR fingerprint = ?"
            args.append(fingerprint)
        if node_id:
            q += " OR node_id = ?"
            args.append(node_id)
            node = self.store.get(node_id)
            if node is not None:
                # Older deep handoffs, and handoffs made before a declaration
                # existed, have only its name. Keep their session notes visible.
                q += (" OR (node_id IS NULL AND kind = ? AND name = ?"
                      " AND json_extract(meta, '$.item_kind') IN ('prove','deep'))")
                args += [HANDED_UP, node.name]
        q += ")"
        if kinds:
            q += f" AND kind IN ({','.join('?' * len(kinds))})"
            args += list(kinds)
        q += " ORDER BY id"
        out = []
        for r in self.conn.execute(q, args):
            d = dict(r)
            d["lemmas_wanted"] = json.loads(d["lemmas_wanted"] or "[]")
            d["meta"] = json.loads(d["meta"] or "{}")
            out.append(d)
        return out

    # ------------------------------------------------------------- verdicts
    def _proved_count(self) -> tuple[int, int]:
        r = self.conn.execute(
            "SELECT COUNT(*) n, COALESCE(MAX(proved_seq), 0) s FROM nodes WHERE status='proved'"
        ).fetchone()
        return int(r["n"]), int(r["s"])

    def get(self, fingerprint: str) -> dict[str, Any] | None:
        r = self.conn.execute(
            "SELECT * FROM statement_memory WHERE fingerprint=?", (fingerprint,)
        ).fetchone()
        return self._row(r) if r else None

    def lookup(self, fingerprint: str, elab_fp: str = "", *,
               accept: Callable[[dict[str, Any]], bool] | None = None) -> dict[str, Any] | None:
        """The live verdict on this statement, by either fingerprint."""
        rows = self.conn.execute(
            "SELECT * FROM statement_memory WHERE verdict != ? AND"
            " (fingerprint = ? OR (? != '' AND elab_fp = ?))"
            " ORDER BY updated_at DESC",
            (SETTLED, fingerprint, elab_fp, elab_fp),
        ).fetchall()
        for r in rows:
            row = self._row(r)
            if accept is None or accept(row):
                return row
        return None

    @staticmethod
    def _row(r) -> dict[str, Any]:
        d = dict(r)
        d["names"] = json.loads(d.get("names") or "[]")
        return d

    def record_verdict(
        self,
        *,
        verdict: str,
        evidence: str = "",
        node: Node | None = None,
        kind: str = "theorem",
        statement: str = "",
        body: str = "",
        informal: str = "",
        topic: str = "",
        name: str = "",
        fingerprint: str = "",
        elab_fp: str = "",
        strength: str = "agents",
    ) -> str:
        """Remember what this statement turned out to be. Returns its fingerprint."""
        if verdict not in VERDICTS:
            raise ValueError(f"unknown verdict {verdict!r}")
        if node is not None:
            kind, statement, informal = node.kind, node.statement, node.informal
            topic, name = node.topic, node.name
            body = node.proof if node.kind in DEFINITION_KINDS else ""
            fingerprint = fingerprint or self.node_fp(node)
            elab_fp = elab_fp or node.meta.get("elab_fp", "")
        fingerprint = fingerprint or self.fingerprint_of(kind, statement, body)
        now = time.time()
        size, seq = self._proved_count()
        prior = self.get(fingerprint)
        names = list((prior or {}).get("names") or [])
        if name and name not in names:
            names.append(name)
        retries = int((prior or {}).get("retries") or 0)
        retry_after = None
        if verdict == "out_of_reach":
            # Each round of retries that also failed doubles the wait.
            factor = 2 ** (retries // max(1, self.cfg.memory_max_retries))
            retry_after = now + self.cfg.memory_cooldown_days * 86400 * factor
        agg = self.conn.execute(
            "SELECT COUNT(*) n, COALESCE(SUM(cost_usd), 0) c FROM attempts"
            " WHERE fingerprint=? AND kind='prove'",
            (fingerprint,),
        ).fetchone()
        with self.store.tx() as c:
            c.execute(
                "INSERT INTO statement_memory (fingerprint, elab_fp, canonical, kind,"
                " statement, informal, topic, names, verdict, evidence, attempts_total,"
                " cost_total, kb_size_at_verdict, seq_at_verdict, strength, retries,"
                " retry_after, unblocked, created_at, updated_at)"
                " VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,'',?,?)"
                " ON CONFLICT(fingerprint) DO UPDATE SET"
                " elab_fp=CASE WHEN excluded.elab_fp != '' THEN excluded.elab_fp ELSE elab_fp END,"
                " informal=CASE WHEN excluded.informal != '' THEN excluded.informal ELSE informal END,"
                " names=excluded.names, verdict=excluded.verdict, evidence=excluded.evidence,"
                " attempts_total=excluded.attempts_total, cost_total=excluded.cost_total,"
                " kb_size_at_verdict=excluded.kb_size_at_verdict,"
                " seq_at_verdict=excluded.seq_at_verdict, strength=excluded.strength,"
                " retry_after=excluded.retry_after, unblocked='', updated_at=excluded.updated_at",
                (
                    fingerprint,
                    elab_fp,
                    canonical_statement(statement, body),
                    kind,
                    statement.strip(),
                    (informal or "").strip(),
                    topic,
                    json.dumps(names),
                    verdict,
                    (evidence or "").strip()[:4000],
                    int(agg["n"]),
                    float(agg["c"]),
                    size,
                    seq,
                    strength if strength in STRENGTH else "agents",
                    retries,
                    retry_after,
                    now,
                    now,
                ),
            )
        self.store.log("memory", "verdict", node.id if node else None,
                       fingerprint=fingerprint, verdict=verdict, name=name,
                       evidence=_one_line(evidence, 300))
        return fingerprint

    def settle(self, fingerprint: str) -> None:
        """The statement was proved after all: its history stays, its block goes."""
        with self.store.tx() as c:
            c.execute(
                "UPDATE statement_memory SET verdict=?, updated_at=? WHERE fingerprint=?",
                (SETTLED, time.time(), fingerprint),
            )

    def unblock(self, fingerprint: str, why: str) -> bool:
        with self.store.tx() as c:
            cur = c.execute(
                "UPDATE statement_memory SET unblocked=?, updated_at=? WHERE fingerprint=?",
                (why.strip() or "unblocked by a maintainer", time.time(), fingerprint),
            )
        return cur.rowcount > 0

    def admit_retry(self, fingerprint: str) -> None:
        with self.store.tx() as c:
            c.execute(
                "UPDATE statement_memory SET retries=retries+1, unblocked='', updated_at=?"
                " WHERE fingerprint=?",
                (time.time(), fingerprint),
            )

    # ------------------------------------------------------------ the gate
    def check(
        self,
        *,
        fingerprint: str,
        elab_fp: str = "",
        strength: str = "agents",
        override: str = "",
        accept: Callable[[dict[str, Any]], bool] | None = None,
    ) -> Gate | None:
        """What memory says about a statement about to enter. None: nothing known."""
        row = self.lookup(fingerprint, elab_fp, accept=accept)
        if row is None:
            return None
        fp, verdict = row["fingerprint"], row["verdict"]
        if override.strip():
            return Gate(fp, verdict, True, f"memory overridden: {override.strip()}")
        if verdict in CONDITIONAL:
            ok, why = self.retry_condition(row, strength)
            if ok:
                return Gate(fp, verdict, True, why)
            return Gate(fp, verdict, False, self.explain(row, retry_needs=why))
        return Gate(fp, verdict, False, self.explain(row))

    def related_progress(self, row: dict[str, Any]) -> list[str]:
        """Nodes proved since the verdict that bear on this statement.

        Related means machine-checkably related: a lemma a Prover asked for
        while failing on it, a knowledge-base constant the statement uses, or a
        new theorem about one of those constants.
        """
        wanted: set[str] = set()
        for a in self.attempts(fingerprint=row["fingerprint"]):
            wanted.update(a["lemmas_wanted"])
        used = {t for t in re.findall(r"[A-Za-z_][\w.']*", row["statement"])}
        kb_consts = {
            r["name"]
            for r in self.conn.execute(
                "SELECT name FROM nodes WHERE status='proved' AND kind != 'theorem'"
            )
            if r["name"] in used
        }
        out = []
        for r in self.conn.execute(
            "SELECT name, statement FROM nodes WHERE status='proved' AND proved_seq > ?"
            " ORDER BY proved_seq",
            (row["seq_at_verdict"],),
        ):
            mentions = set(re.findall(r"[A-Za-z_][\w.']*", r["statement"]))
            if r["name"] in wanted or r["name"] in used or (kb_consts & mentions):
                out.append(r["name"])
        return out

    def retry_condition(self, row: dict[str, Any], strength: str) -> tuple[bool, str]:
        """(may it be tried again now, why -- or what it is waiting for)."""
        if row.get("unblocked"):
            return True, f"unblocked by a maintainer: {row['unblocked']}"
        if STRENGTH.get(strength, 0) > STRENGTH.get(row.get("strength") or "agents", 0):
            return True, f"retry by a stronger prover ({strength}) than the one that failed"
        verdict = row["verdict"]
        if verdict in ("out_of_reach", "unformalizable"):
            related = self.related_progress(row)
            if related:
                return True, (
                    "retry: the knowledge base has since proved related results: "
                    + ", ".join(related[:8])
                )
        if verdict == "out_of_reach" and row.get("retry_after"):
            size, _ = self._proved_count()
            base = max(1, int(row.get("kb_size_at_verdict") or 0))
            grown = (size - base) / base
            if time.time() >= row["retry_after"] and grown >= self.cfg.memory_growth:
                return True, (
                    f"retry: the cooldown is over and the knowledge base has grown "
                    f"{grown:.0%} since the verdict"
                )
        needs = {
            "out_of_reach": "a related result proved here (a lemma the Prover asked "
            "for, or one about a constant it uses), a stronger prover, or the "
            f"cooldown over with {self.cfg.memory_growth:.0%} growth",
            "unformalizable": "the missing infrastructure proved here, or a "
            "maintainer's `aftd memory unblock`",
            "false_claimed": "a stronger prover, or a maintainer's `aftd memory "
            "unblock` (a Lean proof of its negation would settle it instead)",
            "rejected": "a stronger prover, or a maintainer's `aftd memory unblock`",
        }.get(verdict, "a maintainer's `aftd memory unblock`")
        return False, needs

    # ------------------------------------------------------------ reading
    def explain(self, row: dict[str, Any], retry_needs: str = "") -> str:
        """Why a statement is refused, with what was tried -- for the submitter."""
        names = ", ".join(f"`{n}`" for n in row["names"]) or "(unnamed)"
        lines = [
            f"memory: this statement (fingerprint {row['fingerprint']}) has been seen "
            f"before as {names}: {VERDICT_TEXT.get(row['verdict'], row['verdict'])}.",
        ]
        if row.get("evidence"):
            lines.append(f"  evidence: {_one_line(row['evidence'], 600)}")
        tried = [a for a in self.attempts(fingerprint=row["fingerprint"]) if a["approach"]]
        if tried:
            lines.append(f"  {len(tried)} recorded approach(es), latest:")
            for a in tried[-3:]:
                lines.append(f"    - [{a['kind']}, {a['outcome']}] {_one_line(a['approach'], 240)}")
        if retry_needs:
            lines.append(f"  It can be retried after: {retry_needs}.")
        else:
            lines.append("  It is not retried. Propose something different -- and if it is "
                         "close to this one, say how it differs.")
        return "\n".join(lines)

    def entry_history(self, ref: str, *, limit: int = 6) -> str:
        """What came of a list entry or paper result before -- handed up, and
        Claude Code's note when it returned it -- for whoever states it next."""
        rows = self.conn.execute("SELECT * FROM attempts WHERE name=? ORDER BY id",
                                 (ref,)).fetchall()[-limit:]
        if not rows:
            return ""
        out = [f"### Earlier attempts at {ref} ({len(rows)} recorded)"]
        for a in rows:
            when = time.strftime("%Y-%m-%d", time.localtime(a["ts"]))
            what = _one_line(a["approach"] or a["error_excerpt"] or "(nothing recorded)", 400)
            out.append(f"- {when} {a['kind']} by {a['agent'] or '?'} -> {a['outcome']}: {what}")
        return "\n".join(out) + "\n"

    def history_text(self, node: Node, *, limit: int = 8) -> str:
        """Everything tried on this statement, for whoever tries next.

        The latest attempt in full, the earlier ones a line each, and the
        routes already ruled out gathered into one list -- the Prover used to
        see only the previous Lean error.
        """
        fp = self.node_fp(node)
        rows = [a for a in self.attempts(fingerprint=fp, node_id=node.id)
                if a["kind"] in ("prove", "decompose", "triage", "retire", HANDED_UP)]
        if not rows:
            return ""
        out = [f"### Earlier attempts at this statement ({len(rows)} recorded)"]
        earlier, last = rows[:-1][-limit:], rows[-1]
        for a in earlier:
            when = time.strftime("%Y-%m-%d", time.localtime(a["ts"]))
            what = _one_line(a["approach"] or a["error_excerpt"] or "(nothing recorded)", 200)
            out.append(f"- {when} {a['kind']} by {a['agent'] or '?'} -> {a['outcome']}"
                       f"{' (' + a['failure_class'] + ')' if a['failure_class'] else ''}: {what}")
        when = time.strftime("%Y-%m-%d", time.localtime(last["ts"]))
        out.append(f"- latest, {when}: {last['kind']} by {last['agent'] or '?'} -> {last['outcome']}")
        if last["approach"]:
            out.append("  approach: " + last["approach"].strip()[:2500])
        if last["error_excerpt"]:
            out.append("  where Lean stopped it:\n" + last["error_excerpt"].strip()[:1500])
        ruled = []
        for a in rows:
            ruled += a["meta"].get("ruled_out") or []
        if ruled:
            out.append("\nRoutes already ruled out -- do not try these again unless you "
                       "can say what is different:")
            out += [f"- {_one_line(r, 220)}" for r in dict.fromkeys(ruled)]
        wanted = [w for a in rows for w in a["lemmas_wanted"]]
        if wanted:
            out.append("Lemmas earlier attempts wanted: " + ", ".join(dict.fromkeys(wanted)))
        return "\n".join(out) + "\n"

    PREFETCH_QUESTION = (
        "Before another attempt at proving `{name}`: what does memory hold that bears on "
        "it? Earlier attempts at this statement and at closely related ones (the same open "
        "problem, its parent or sibling lemmas, statements about the same objects), which "
        "approaches failed and where they got stuck, which lemmas, tactics or constructions "
        "worked on related statements, and any computation or counterexample about it. "
        "Statement: {statement}")

    def prefetched_recall(self, node: Node) -> str:
        """The Recaller's answer about `node`, asked for before this attempt
        (daily.py, `prefetch_recall`), if nothing was tried on it since."""
        row = self.conn.execute(
            "SELECT payload FROM events WHERE agent='recall' AND kind='prefetch' AND node_id=?"
            " ORDER BY id DESC LIMIT 1", (node.id,)).fetchone()
        if row is None:
            return ""
        d = json.loads(row["payload"])
        last = self.conn.execute("SELECT COALESCE(MAX(id), 0) FROM attempts WHERE node_id=?",
                                 (node.id,)).fetchone()[0]
        if int(d.get("after_attempt", -1)) < last or not d.get("found"):
            return ""
        return ("### What memory holds about this and related statements (the Recaller's "
                "answer; #n are attempt ids, `memory_search` finds them)\n"
                + d.get("answer", "").strip() + "\n")

    def decomposition_history(self, node: Node) -> str:
        """Earlier splits of this node and what became of the pieces."""
        rows = self.attempts(node_id=node.id, kinds=("decompose",))
        if not rows:
            return ""
        out = [f"### Earlier decompositions of this node ({len(rows)})"]
        for a in rows:
            added = a["meta"].get("added") or []
            fates = []
            for name in added:
                n = self.store.by_name(name)
                fates.append(f"{name} [{n.status if n else 'gone'}]")
            out.append(f"- {a['outcome']}: {_one_line(a['approach'], 300)}")
            if fates:
                out.append("  lemmas added: " + ", ".join(fates))
        stuck = [a for a in self.attempts(node_id=node.id, kinds=("prove",)) if a["meta"].get("stuck_at")]
        if stuck:
            out.append("Where provers got stuck:")
            out += [f"- {_one_line(a['meta']['stuck_at'], 220)}" for a in stuck[-5:]]
        out.append("A new split has to avoid what failed above: say in the plan which "
                   "earlier failure each new lemma gets around.")
        return "\n".join(out) + "\n"

    def failures(
        self,
        *,
        topic: str | None = None,
        verdict: str | None = None,
        query: str = "",
        limit: int = 20,
    ) -> list[dict[str, Any]]:
        q, args = "SELECT * FROM statement_memory WHERE verdict != ?", [SETTLED]
        if topic:
            q += " AND topic = ?"
            args.append(topic)
        if verdict:
            q += " AND verdict = ?"
            args.append(verdict)
        if query:
            like = f"%{query}%"
            q += (" AND (names LIKE ? OR informal LIKE ? OR statement LIKE ? OR evidence LIKE ?"
                  " OR fingerprint IN (SELECT fingerprint FROM attempts WHERE approach LIKE ?))")
            args += [like] * 5
        q += " ORDER BY updated_at DESC LIMIT ?"
        args.append(limit)
        return [self._row(r) for r in self.conn.execute(q, args)]

    def near(self, text: str, *, topic: str | None = None, limit: int = 3,
             min_similarity: float = 0.3) -> list[tuple[float, dict[str, Any]]]:
        """Remembered failures whose wording is close to `text` (word overlap)."""
        want = _tokens(text)
        scored = []
        for row in self.failures(topic=topic, limit=500):
            s = _similarity(want, _tokens(f"{row['informal']} {row['statement']}"))
            if s >= min_similarity:
                scored.append((s, row))
        scored.sort(key=lambda x: -x[0])
        return scored[:limit]

    def topic_failures_text(self, topic: str, focus: str = "", limit: int = 8) -> str:
        """For the Proposer: what this topic already tried and lost, most relevant first."""
        rows = self.failures(topic=topic, limit=200)
        if not rows:
            return ""
        want = _tokens(focus)
        rows.sort(key=lambda r: -_similarity(want, _tokens(f"{r['informal']} {r['statement']}")))
        out = []
        for r in rows[:limit]:
            names = "/".join(r["names"][:2]) or r["fingerprint"]
            out.append(f"- {names} [{r['verdict']}]: {_one_line(r['informal'] or r['statement'], 160)}"
                       f"\n    why: {_one_line(r['evidence'], 200) or VERDICT_TEXT.get(r['verdict'], '')}")
        return "\n".join(out)

    def search_text(self, query: str = "", *, topic: str | None = None,
                    verdict: str | None = None, limit: int = 15) -> str:
        rows = self.failures(topic=topic, verdict=verdict, query=query, limit=limit)
        if not rows:
            return f"Nothing in memory matches {query!r}."
        out = []
        for r in rows:
            out.append(
                f"- {', '.join(r['names']) or '(unnamed)'}  [{r['verdict']}, {r['topic']}, "
                f"fp {r['fingerprint']}, {r['attempts_total']} prove attempt(s)]\n"
                f"    {_one_line(r['informal'], 200)}\n"
                f"    {_one_line(r['statement'], 300)}\n"
                f"    why: {_one_line(r['evidence'], 300)}"
            )
        return "\n".join(out)

    def attempt(self, aid: int) -> dict[str, Any] | None:
        row = self.conn.execute("SELECT * FROM attempts WHERE id=?", (aid,)).fetchone()
        if row is None:
            return None
        d = dict(row)
        d["lemmas_wanted"] = json.loads(d["lemmas_wanted"] or "[]")
        d["meta"] = json.loads(d["meta"] or "{}")
        return d

    def last_attempt_id(self) -> int:
        return int(self.conn.execute("SELECT COALESCE(MAX(id), 0) FROM attempts").fetchone()[0])

    def search_attempts(self, query: str = "", *, topic: str | None = None,
                        kinds: Sequence[str] = (), limit: int = 15) -> list[dict[str, Any]]:
        """Attempts of every outcome -- proofs that worked included -- and experiments."""
        q, args = "SELECT * FROM attempts WHERE 1=1", []
        if query:
            like = f"%{query}%"
            q += (" AND (name LIKE ? OR approach LIKE ? OR error_excerpt LIKE ?"
                  " OR meta LIKE ? OR lemmas_wanted LIKE ?)")
            args += [like] * 5
        if kinds:
            q += f" AND kind IN ({','.join('?' * len(kinds))})"
            args += list(kinds)
        if topic:
            q += (" AND (json_extract(meta, '$.topic') = ? OR node_id IN"
                  " (SELECT id FROM nodes WHERE topic = ?))")
            args += [topic, topic]
        # Blocked repeats say nothing new; they are counted, not shown.
        q += " AND outcome != 'blocked' ORDER BY id DESC LIMIT ?"
        args.append(limit)
        out = []
        for r in self.conn.execute(q, args):
            d = dict(r)
            d["lemmas_wanted"] = json.loads(d["lemmas_wanted"] or "[]")
            d["meta"] = json.loads(d["meta"] or "{}")
            out.append(d)
        return out

    @staticmethod
    def attempt_line(a: dict[str, Any]) -> str:
        when = time.strftime("%Y-%m-%d", time.localtime(a["ts"]))
        head = (f"- #{a['id']} {when} {a['kind']}"
                f"{'/' + a['channel'] if a['channel'] else ''} by {a['agent'] or '?'}"
                f"{' on `' + a['name'] + '`' if a['name'] else ''} -> {a['outcome']}"
                f"{' (' + a['failure_class'] + ')' if a['failure_class'] else ''}")
        lines = [head]
        if a["approach"]:
            lines.append(f"    {_one_line(a['approach'], 300)}")
        if a["kind"] == "experiment":
            lines.append(f"    code: {_one_line(a['meta'].get('code', ''), 300)}")
            lines.append(f"    output: {_one_line(a['meta'].get('output', ''), 400)}")
        elif a["kind"] == "question":
            m = a["meta"]
            lines.append(f"    score {m.get('score', '?')} {m.get('scores', {})}; "
                         f"{m.get('axis', '?')} of `{m.get('baseline', '?')}`: "
                         f"{_one_line(m.get('informal') or m.get('statement', ''), 240)}")
        elif a["kind"] == "roundtrip":
            m = a["meta"]
            lines.append(f"    English {m.get('verdict', '?')}, Lean {m.get('lean_verdict', '?')}; "
                         f"the Lean reads: {_one_line(m.get('reading', ''), 240)}")
            issues = (m.get("issues") or []) + (m.get("lean_issues") or [])
            if issues:
                lines.append(f"    ! {_one_line('; '.join(map(str, issues)), 240)}")
        elif a["error_excerpt"]:
            lines.append(f"    stopped at: {_one_line(a['error_excerpt'], 240)}")
        return "\n".join(lines)

    def search_all(self, query: str = "", *, topic: str | None = None,
                   verdict: str | None = None, limit: int = 15) -> str:
        """Verdicts on statements, then attempts and experiments -- the whole record."""
        parts = []
        rows = self.failures(topic=topic, verdict=verdict, query=query, limit=limit)
        if rows:
            parts.append("## Statements with a verdict\n" + self.search_text(
                query, topic=topic, verdict=verdict, limit=limit))
        if not verdict and query and (opened := self.open_items(query)):
            parts.append("## Open: handed up to Claude Code, not resolved\n" + "\n".join(
                f"- [{d['meta'].get('item_kind', '?')}] {d['name']}: {_one_line(d['approach'], 240)}"
                for d in opened[:limit]))
        if not verdict:
            atts = self.search_attempts(query, topic=topic, limit=limit)
            if atts:
                parts.append("## Attempts and experiments (newest first)\n"
                             + "\n".join(self.attempt_line(a) for a in atts))
        return "\n\n".join(parts) or f"Nothing in memory matches {query!r}."

    def open_items(self, query: str = "") -> list[dict[str, Any]]:
        """Everything handed up and not resolved: the last `handed_up` record
        of each thing says "open", and the facts agree (`inbox.resolution`) --
        a statement still unproved, an entry still without one. Newest first."""
        last: dict[tuple[str, str], dict[str, Any]] = {}
        for r in self.conn.execute(f"SELECT * FROM attempts WHERE kind='{HANDED_UP}' ORDER BY id"):
            d = dict(r)
            d["meta"] = json.loads(d["meta"] or "{}")
            last[(d["meta"].get("item_kind", ""), d["name"])] = d
        from .inbox import resolution
        out = []
        for (kind, ref), d in last.items():
            if d["outcome"] != "open" or resolution(self.store, kind, ref):
                continue
            if query and query.lower() not in json.dumps(d, default=str).lower():
                continue
            out.append(d)
        return sorted(out, key=lambda d: -d["ts"])

    def open_text(self, query: str = "", limit: int = 30) -> str:
        rows = self.open_items(query)
        lines = [f"- {time.strftime('%Y-%m-%d', time.localtime(d['ts']))} "
                 f"[{d['meta'].get('item_kind', '?')}] {d['name']}: {_one_line(d['approach'], 240)}"
                 + (f" (tried: {_one_line(d['error_excerpt'], 200)})" if d["error_excerpt"] else "")
                 for d in rows[:limit]]
        return (f"{len(rows)} open item(s), handed up and not resolved:\n" + "\n".join(lines)
                if rows else "Nothing open.")

    def stats(self) -> dict[str, Any]:
        verdicts = {r["verdict"]: r["c"] for r in self.conn.execute(
            "SELECT verdict, COUNT(*) c FROM statement_memory GROUP BY verdict")}
        outcomes = {f"{r['kind']}:{r['outcome']}": r["c"] for r in self.conn.execute(
            "SELECT kind, outcome, COUNT(*) c FROM attempts GROUP BY kind, outcome")}
        return {"verdicts": verdicts, "attempts": outcomes}

    # ------------------------------------------------------------ backfill
    def backfill(self) -> dict[str, int]:
        """Carry what the database already knows into memory. Safe to repeat.

        Retired nodes become verdicts (their `last_error` says why); the event
        log's attempts, retirements and decompositions become attempt records
        without an approach, since nobody wrote one down at the time.
        """
        counts = {"verdicts": 0, "attempts": 0}
        self._fill_node_fingerprints()
        done = {r["meta_event"] for r in self.conn.execute(
            "SELECT json_extract(meta, '$.event') meta_event FROM attempts"
            " WHERE json_extract(meta, '$.event') IS NOT NULL")}
        kinds = {"attempt": "prove", "decompose": "decompose", "node_rejected": "retire",
                 "node_parked": "retire"}
        rows = self.conn.execute(
            "SELECT * FROM events WHERE kind IN ('attempt','decompose','node_rejected','node_parked')"
            " ORDER BY id").fetchall()
        for ev in rows:
            if ev["id"] in done or not ev["node_id"]:
                continue
            node = self.store.get(ev["node_id"])
            if node is None:
                continue
            p = json.loads(ev["payload"] or "{}")
            if ev["kind"] == "attempt":
                outcome = (p.get("kind") or ("failed" if not p.get("ok") else "submitted"))
                if outcome == "decompose":
                    outcome = "decomposed"
                elif not p.get("ok"):
                    outcome = "budget" if "budget" in (p.get("reason") or "") else "failed"
            elif ev["kind"] == "decompose":
                outcome = ((p.get("result") or {}).get("outcome")) or ("ok" if p.get("ok") else "failed")
            else:
                outcome = "rejected" if ev["kind"] == "node_rejected" else "parked"
            approach = ((p.get("result") or {}).get("summary") or "") if ev["kind"] == "decompose" else ""
            aid = self.record_attempt(
                kind=kinds[ev["kind"]], outcome=outcome, node=node, agent=ev["agent"],
                approach=approach, error_excerpt=p.get("reason", "") if ev["kind"] != "attempt" else "",
                turns=int(p.get("turns") or 0), elapsed=float(p.get("elapsed") or 0),
                meta={"event": ev["id"], "backfilled": True,
                      "added": (p.get("result") or {}).get("added") or []},
            )
            with self.store.tx() as c:
                c.execute("UPDATE attempts SET ts=? WHERE id=?", (ev["ts"], aid))
            counts["attempts"] += 1
        for n in self.store.nodes(status="rejected"):
            fp = self.node_fp(n)
            if self.get(fp) is not None:
                continue
            verdict = classify_reason(n.last_error)
            if not verdict:
                continue
            self.record_verdict(verdict=verdict, evidence=n.last_error or "(no reason recorded)",
                                node=n, fingerprint=fp)
            counts["verdicts"] += 1
        return counts
