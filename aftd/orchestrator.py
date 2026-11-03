"""The scheduler that runs the three agents forever.

The important design decision is that *the scheduler is not an LLM*. Which node
to work on, when to propose, when to escalate and when to give up are decided by
deterministic rules over the DAG. The agents supply judgment (what is worth
stating, how to prove it, how to split it); the scheduler supplies control. That
split is what keeps a long autonomous run from wandering.
"""

from __future__ import annotations

import json
import signal
import threading
import os
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from typing import Any

from .agents.manager import Manager
from .agents.proposer import Proposer
from .agents.prover import Prover
from .agents.referee import Referee
from .agents.roundtrip import RoundTrip
from .config import Config
from .kb import KnowledgeBase, Node, OpenProblems, Store
from .kb.candidates import Candidates
from .kb.paper_results import PaperResults
from .kb.curriculum import DOMAIN_BY_NAME, DOMAIN_NAMES, all_topics
from .kb.curriculum import install as install_curriculum
from .llm import estimate_cost, make_llm
from .search import Corpus, Retrieval

# Called with the signal's number whenever a stop signal arrives: the daemon
# writes down who could have sent it (daemon.who_signalled).
on_signal = None


def _update_unless_proved(store: Store, node_id: str, **fields: Any) -> bool:
    """Apply a stale attempt's outcome only while the target is unproved."""
    if "meta" in fields:
        fields["meta"] = json.dumps(fields["meta"])
    fields["updated_at"] = time.time()
    sets = ", ".join(f"{key}=?" for key in fields)
    with store.tx() as c:
        return bool(c.execute(
            f"UPDATE nodes SET {sets} WHERE id=? AND status IN ('stated','proving','stuck')",
            (*fields.values(), node_id),
        ).rowcount)


@dataclass
class RunState:
    iteration: int = 0
    started: float = field(default_factory=time.time)
    cost: float = 0.0
    focus_topic: str | None = None
    # Set by `run --topic`: the operator's choice, which the Manager's
    # direction does not override.
    topic_pinned: bool = False
    guidance: str = ""
    last_topics: list[str] = field(default_factory=list)
    idle_rounds: int = 0
    stop: bool = False


class Orchestrator:
    def __init__(self, cfg: Config, log=None):
        self.cfg = cfg
        self.log = log or (lambda m: print(m, flush=True))
        self.store = Store(cfg.db_path)
        install_curriculum(self.store)
        self.kb = KnowledgeBase.open(cfg, self.store, log=self.log)
        self.env = self.kb.env
        self.retrieval = Retrieval(self.env, self.store)
        self.corpus = Corpus(cfg.papers_dir)
        self.problems = OpenProblems(self.store)
        self.paper_results = PaperResults(self.store)
        self.llm = make_llm(cfg, log=self.log, on_usage=self._on_usage)
        # The round trip runs on the same client but is deliberately not an
        # agent: it holds no tools and no conversation, so nothing it reads can
        # steer the run.
        self.roundtrip = (
            RoundTrip(cfg, self.llm, self.store, log=self.log, env=self.env)
            if cfg.roundtrip
            else None
        )
        self.state = RunState()
        unknown = [d for d in cfg.active_domains if d not in DOMAIN_NAMES]
        if unknown:
            raise ValueError(f"unknown domain(s) {unknown}; known: {DOMAIN_NAMES}")
        self.domains: list[str] = list(cfg.active_domains) or list(DOMAIN_NAMES)
        self._lock = threading.Lock()
        self._claimed: set[str] = set()
        self._recover_claims()

    def _recover_claims(self) -> None:
        """Hand back nodes a previous process died holding.

        `proving` is a claim, and the claim set lives in memory -- so a crash or
        a `kill -9` mid-attempt leaves the node marked `proving` forever, and
        `ready_to_prove` only ever looks at `stated`/`stuck`. Nothing else would
        notice: the node simply stops being worked on. At startup no worker can
        legitimately hold a claim, so every one of them is stale.
        """
        # A claim is stale when its process is gone: the daemon's two lanes
        # (aftd/daemon.py) prove side by side, and one starting must not take
        # back what the other is working on.
        def alive(pid) -> bool:
            try:
                os.kill(int(pid), 0)
            except (ProcessLookupError, ValueError, TypeError):
                return False
            except PermissionError:
                return True
            return int(pid) != os.getpid()

        stale = [n for n in self.store.nodes(status=["proving"])
                 if not alive(n.meta.get("claimed_by"))]
        for n in stale:
            self.store.update(n.id, status="stated")
            self.store.log("orchestrator", "reclaimed", n.id, name=n.name)
        if stale:
            self.log(
                f"recovered {len(stale)} node(s) left mid-proof by an earlier run: "
                + ", ".join(n.name for n in stale)
            )

    # ------------------------------------------------------------ accounting
    def _on_usage(self, agent: str, model: str, usage: Any) -> None:
        self.store.record_usage(agent, model, usage)
        with self._lock:
            self.state.cost += estimate_cost(
                model,
                getattr(usage, "input_tokens", 0) or 0,
                getattr(usage, "output_tokens", 0) or 0,
                getattr(usage, "cache_read_input_tokens", 0) or 0,
                getattr(usage, "cache_creation_input_tokens", 0) or 0,
            )

    # ---------------------------------------------------------------- agents
    def _proposer(self) -> Proposer:
        return Proposer(
            self.cfg,
            self.cfg.proposer,
            self.llm,
            self.store,
            self.kb,
            self.retrieval,
            self.log,
            corpus=self.corpus,
            roundtrip=self.roundtrip,
            problems=self.problems,
            referee=(Referee(self.cfg, self.cfg.referee or self.cfg.verifier, self.llm, self.log)
                     if self.cfg.question_scoring else None),
        )

    def _prover(self) -> Prover:
        return Prover(
            self.cfg,
            self.cfg.prover,
            self.llm,
            self.store,
            self.kb,
            self.retrieval,
            self.log,
        )

    def _manager(self) -> Manager:
        return Manager(
            self.cfg,
            self.cfg.manager,
            self.llm,
            self.store,
            self.kb,
            self.retrieval,
            self.log,
            corpus=self.corpus,
        )

    # ----------------------------------------------------------- policy bits
    def coverage_report(self, all_domains: bool = False) -> str:
        rows = self.store.coverage(None if all_domains else self.domains)
        by_domain: dict[str, list[dict]] = {}
        for r in rows:
            by_domain.setdefault(r["domain"] or "(none)", []).append(r)
        lines = []
        for dom in sorted(by_domain):
            lines.append(f"[{dom}]")
            for r in sorted(by_domain[dom], key=lambda x: x["name"]):
                lines.append(
                    f"  {r['name']:<24}{r['proved']:>7} proved"
                    f"{r['open']:>6} open{r['target']:>7} target"
                    f"{r['deficit']:>8} deficit"
                )
        return "\n".join(lines)

    def pick_topic(self) -> str:
        """Deterministic coverage steering: the thin areas win.

        Weighting by open nodes stops the system from piling unproved statements
        into one area, and the recent-topic penalty stops it from grinding on a
        single topic for the whole run.
        """
        rows = [r for r in self.store.coverage(self.domains) if r["deficit"] > 0]
        if not rows:
            rows = self.store.coverage(self.domains)
        recent = self.state.last_topics[-3:]

        def score(r: dict) -> tuple:
            penalty = 1 + recent.count(r["name"])
            return (-(r["deficit"] / ((1 + r["open"]) * penalty)), r["name"])

        if self.state.topic_pinned and self.state.focus_topic:
            return self.state.focus_topic
        if self.state.focus_topic:
            for r in rows:
                if (
                    r["name"] == self.state.focus_topic
                    and r["open"] < self.cfg.frontier_target
                ):
                    return r["name"]
        return min(rows, key=score)["name"]

    # A paper result counts as research material for this long after it was read.
    RESULT_FRESH_DAYS = 30
    # How far back the Proposer's earlier batches count against a topic.
    RECENT_BATCH_DAYS = 7

    def pick_research_topic(self) -> str:
        """For new questions: the topic with the most research material.

        Questions varied from textbook nodes are textbook questions; the ones
        worth asking come from what recent papers prove and leave open. The
        weight is the open problems a prover could attack (tractability 2 or
        more) plus the paper results read in the last month; topics given a
        batch in the past week (or earlier in this run) are divided down, so
        one rich topic does not take every day. No material anywhere: the
        coverage choice.
        """
        allowed = {r["name"] for r in self.store.coverage(self.domains)}
        weight: dict[str, int] = {}
        for p in self.problems.all(status="open"):
            if p.topic in allowed and p.tractability >= 2:
                weight[p.topic] = weight.get(p.topic, 0) + 1
        fresh = time.time() - self.RESULT_FRESH_DAYS * 86400
        for r in self.paper_results.all():
            if r.topic in allowed and r.found_at >= fresh:
                weight[r.topic] = weight.get(r.topic, 0) + 1
        if not weight:
            return self.pick_topic()
        used = self.recent_proposer_topics() + self.state.last_topics

        def score(t: str) -> tuple:
            return (weight[t] / (1 + used.count(t)) ** 2, t)

        return max(weight, key=score)

    def recent_proposer_topics(self) -> list[str]:
        since = time.time() - self.RECENT_BATCH_DAYS * 86400
        rows = self.store.conn.execute(
            "SELECT payload FROM events WHERE agent='proposer' AND kind='batch' AND ts>=?",
            (since,)).fetchall()
        return [json.loads(p or "{}").get("topic", "") for (p,) in rows]

    def paper_results_for(self, topic: str) -> str:
        """The topic's paper results, most recently read first."""
        items = sorted((r for r in self.paper_results.all() if r.topic == topic),
                       key=lambda r: -r.found_at)
        lines = []
        for r in items[: self.cfg.paper_results_in_prompt]:
            src = ", ".join(x for x in (r.source, r.location) if x)
            status = self.paper_results.effective_status(r)
            lean = f" [in Lean: {r.node}, {status}]" if r.node and status != "open" else ""
            lines.append(f"- {r.ref} ({src}){lean}\n  {r.title}: {r.statement[:400]}")
        return "\n".join(lines)

    def topic_blurb(self, topic: str) -> dict[str, Any]:
        """Everything the proposer needs to know about where it is working."""
        info: dict[str, Any] = {
            "topic": topic,
            "topic_title": topic,
            "topic_desc": "",
            "domain": "",
            "domain_title": "",
            "domain_desc": "",
            "mathlib_hint": "",
        }
        for t in self.store.topics():
            if t["name"] == topic:
                info.update(
                    topic_title=t["title"],
                    topic_desc=t["description"],
                    domain=t["domain"],
                )
                break
        d = DOMAIN_BY_NAME.get(info["domain"])
        if d:
            info.update(
                domain_title=d.title,
                domain_desc=d.description,
                mathlib_hint=d.mathlib_hint,
            )
        # The reference list lives in the curriculum, not in the topics table:
        # it is code, it changes with the code, and the database should not hold
        # a stale copy of it.
        for _, t in all_topics():
            if t.name == topic:
                info["sources"] = t.sources
                break
        return info

    def _claim(self, node: Node) -> bool:
        with self._lock:
            if node.id in self._claimed:
                return False
            self._claimed.add(node.id)
        # Atomic across processes: another lane may have taken it meanwhile.
        with self.store.tx() as c:
            took = c.execute(
                "UPDATE nodes SET status='proving', meta=json_set(meta, '$.claimed_by', ?), "
                "updated_at=? WHERE id=? AND status IN ('stated','stuck')",
                (os.getpid(), time.time(), node.id),
            ).rowcount
        if not took:
            with self._lock:
                self._claimed.discard(node.id)
            return False
        return True

    def _release(self, node: Node) -> None:
        with self._lock:
            self._claimed.discard(node.id)

    # -------------------------------------------------------------- actions
    def run_prover(self, node: Node) -> str:
        """Prove one node. Returns a short outcome tag."""
        self.log(
            f"  prover -> {node.name}  (attempt {node.attempts + 1}, "
            f"topic {node.topic}, depth {node.depth})"
        )
        self.store.bump_attempts(node.id)
        cost0 = self.state.cost
        prover = self._prover()
        try:
            run = prover.prove(node)
        except Exception as e:
            # An API or REPL failure says nothing about the statement: it is
            # recorded, but not counted against the node.
            self.store.update(node.id, attempts=max(0, node.attempts))
            self.kb.memory.record_attempt(
                kind="prove", outcome="infra_error", node=node, agent="prover",
                model=self.cfg.prover.model, effort=self.cfg.prover.effort,
                failure_class="infra_error", error_excerpt=f"{type(e).__name__}: {e}",
            )
            raise
        kind = (run.result or {}).get("kind") if run.ok else None
        self.store.log("prover", "attempt", node.id, ok=run.ok, reason=run.reason,
                       turns=run.turns, elapsed=run.elapsed, kind=kind)
        fresh = self.store.get(node.id) or node
        self._record_prove_attempt(fresh, run, prover.debrief, kind, cost0)

        if kind == "proved":
            self.log(f"  PROVED {node.name}  ({run.turns} turns, {run.elapsed:.0f}s)")
            return "proved"

        # A different session may have accepted a proof while this prover was
        # still working.  Its stale result must not undo that proof or trigger
        # a decomposition of the now-solved statement.
        current = self.store.get(node.id)
        if current and current.status == "proved":
            self.log(f"  {node.name}: another session already proved it")
            return "proved"

        if kind == "decompose":
            if not _update_unless_proved(self.store, node.id, status="stuck"):
                return "proved" if (self.store.get(node.id) or node).status == "proved" else "retry"
            self.log(f"  {node.name}: prover escalated -> manager decompose")
            self.run_manager_decompose(fresh, run.result)
            return "decomposed"

        if kind == "escalate":
            self._hand_up_proof(fresh, run.result.get("why", ""), run.result.get("tried", ""))
            if (self.store.get(node.id) or node).status == "proved":
                return "proved"
            return "escalated"

        if kind == "problem":
            if run.result.get("refuted_by"):
                self.log(f"  {node.name}: REFUTED in Lean by {run.result['refuted_by']}")
                return "disproved"
            if not _update_unless_proved(
                self.store,
                node.id,
                status="stuck",
                last_error=f"prover reported {run.result.get('problem')}: "
                f"{run.result.get('explanation','')[:2000]}",
            ):
                return "proved" if (self.store.get(node.id) or node).status == "proved" else "retry"
            self.log(
                f"  {node.name}: prover reported a problem "
                f"({run.result.get('problem')})"
            )
            if run.result.get("problem") == "false":
                # A claim of falsity is checked the way everything else is: its
                # negation goes into the queue, and proving it settles the matter.
                try:
                    res = self.kb.add_refutation(
                        self.store.get(node.id) or fresh,
                        explanation=run.result.get("explanation", ""),
                        origin="orchestrator",
                    )
                    if res.ok and res.node:
                        self.log(f"  queued the negation as {res.node.name}")
                except ValueError as e:
                    self.log(f"  could not state the negation of {node.name}: {e}")
            self.run_manager_decompose(self.store.get(node.id) or fresh, run.result)
            return "problem"

        # Ran out of turns, or stopped without submitting.
        attempts = (self.store.get(node.id) or node).attempts
        if attempts >= self.cfg.prover_max_attempts:
            if not _update_unless_proved(self.store, node.id, status="stuck"):
                return "proved" if (self.store.get(node.id) or node).status == "proved" else "retry"
            self.log(f"  {node.name}: {attempts} failed attempts -> manager decompose")
            self.run_manager_decompose(self.store.get(node.id) or fresh, None)
            return "stuck"
        if not _update_unless_proved(self.store, node.id, status="stated"):
            return "proved" if (self.store.get(node.id) or node).status == "proved" else "retry"
        self.log(f"  {node.name}: attempt failed ({run.reason}); will retry")
        return "retry"

    _PROBLEM_CLASS = {"false": "false_claimed", "unreachable": "out_of_reach",
                      "duplicate": "duplicate_of"}

    def _record_prove_attempt(self, node: Node, run, debrief: dict, kind: str | None,
                              cost0: float) -> None:
        """Everything this attempt leaves behind, success or failure.

        The approach, the step it stuck on, the routes it ruled out, the last
        candidate Lean saw and the rows of its raw tool-call trail -- the
        first-hand record the next attempt, the Manager and the daily report
        draw on.
        """
        result = run.result or {}
        outcome = {"proved": "proved", "decompose": "decomposed", "problem": "problem"}.get(
            kind or "", "budget" if "budget" in run.reason else "failed")
        failure = ""
        if kind == "problem":
            failure = ("disproved" if result.get("refuted_by") else
                       self._PROBLEM_CLASS.get(result.get("problem"), result.get("problem") or ""))
        elif outcome == "budget":
            failure = "budget"
        self.kb.memory.record_attempt(
            kind="prove",
            outcome=outcome,
            node=node,
            agent="prover",
            model=self.cfg.prover.model,
            effort=self.cfg.prover.effort,
            channel="" if kind == "proved" else "failed_path",
            failure_class=failure,
            approach=debrief.get("approach", ""),
            error_excerpt="" if kind == "proved" else node.last_error[-2000:],
            lemmas_wanted=debrief.get("lemmas_wanted", []),
            turns=run.turns,
            elapsed=run.elapsed,
            # Exact only when attempts run one at a time.
            cost_usd=(self.state.cost - cost0) if self.cfg.workers == 1 else 0.0,
            meta={
                "stuck_at": debrief.get("stuck_at", ""),
                "ruled_out": debrief.get("ruled_out", []),
                "avoids": debrief.get("avoids", ""),
                "candidate": (debrief.get("candidate") or "")[:8000],
                "reason": run.reason,
                "events": list(run.events),
                "topic": node.topic,
            },
        )

    def _hand_up_proof(self, node: Node, why: str, tried: str = "") -> bool:
        """Hand a statement the agents cannot prove up to Claude Code's inbox
        (aftd/kb/inbox.py): their Prover leaves it alone while it waits. Once:
        one Claude Code returned is retired or parked as before. Without Claude
        Code, nothing is handed up."""
        current = self.store.get(node.id) or node
        if current.status == "proved" or not self.cfg.claude_code or current.meta.get("handed_up"):
            return False
        from .kb.inbox import Inbox
        if not tried:
            past = self.kb.memory.attempts(node_id=node.id, kinds=("prove", "decompose"))[-4:]
            tried = "; ".join(f"{a['kind']} -> {a['outcome']}: {(a['approach'] or '')[:200]}"
                              for a in past)
        verdict, reason = self._triage_hand_up(node, tried)
        if (self.store.get(node.id) or node).status == "proved":
            return False
        # Only a crux is parked: a question its source poses as open is what the
        # frontier is for (backtest, 2 November: 2 of 12 statements it settled
        # were `posed_open`; no settled one was called a crux).
        if verdict == "open_crux":
            # Not worth a frontier session (agents/handup_triage.py): parked, or
            # retired, with why -- as a returned item would have been.
            self.kb.memory.record_attempt(kind="triage", outcome="parked", node=node,
                                          agent="handup_triage", channel="decision",
                                          failure_class=verdict, approach=reason[:500])
            done = self.kb.reject(node, f"not handed up ({verdict.replace('_', ' ')}): {reason}")
            self.log(f"  {node.name}: not handed up -- {verdict}: {reason[:120]}"
                     + ("" if done else " (parked)"))
            return True
        if verdict == "likely_false":
            why = f"{why}. Triage suspects it is false: {reason} Compute small cases first."
        elif verdict == "posed_open":
            why = (f"{why}. Triage: its source poses this as open, it does not prove it ({reason}) "
                   "-- a research question, not a transcription.")
        Inbox(self.store).add("prove", node.name, title=node.informal[:200], why=why,
                              tried=tried, from_agent="prover",
                              priority=float(node.meta.get("value") or 0))
        meta = dict((self.store.get(node.id) or node).meta, assigned_prover="claude",
                    handed_up=time.time())
        if not _update_unless_proved(self.store, node.id, status="stated", meta=meta):
            return False
        self.log(f"  {node.name}: handed up to Claude Code -- {why[:120]}")
        return True

    def _triage_hand_up(self, node: Node, tried: str) -> tuple[str, str]:
        """The cheap model's verdict on a statement about to be handed up, with
        the open problem it serves (its own, or the nearest one among the
        statements it is a lemma of). `worth_it` when triage is off."""
        if not self.cfg.handup_triage:
            return "worth_it", ""
        from .agents.handup_triage import HandUpTriage
        from .kb.open_problems import OpenProblems
        op_text, seen, frontier = "", {node.id}, [node]
        for _ in range(6):
            nxt = []
            for n in frontier:
                pid = n.meta.get("open_problem_id")
                if pid and (p := OpenProblems(self.store).get(pid)) is not None:
                    op_text = f"{p.ref}: {p.title}\n\n{p.statement}"
                    break
                for d in self.store.dependents(n.id):
                    if d.id not in seen:
                        seen.add(d.id)
                        nxt.append(d)
            if op_text or not nxt:
                break
            frontier = nxt
        t = HandUpTriage(self.cfg, self.cfg.verifier, self.llm, self.log)
        return t.judge(statement=node.statement, informal=node.informal,
                       provenance=node.meta.get("provenance", ""),
                       source=node.meta.get("source", "") or node.meta.get("quote", ""),
                       open_problem=op_text, tried=tried)

    def run_manager_decompose(self, node: Node, escalation: dict | None) -> None:
        if (self.store.get(node.id) or node).status == "proved":
            return
        splits = int(node.meta.get("decompositions", 0))
        budget = int(node.meta.get("max_decompositions", self.cfg.max_decompositions))
        if splits >= budget or node.depth >= self.cfg.max_depth:
            if self._hand_up_proof(node, f"still unproved after {splits} decompositions at "
                                   f"depth {node.depth}"):
                return
            retired = self.kb.reject(
                node,
                f"retired after {splits} decompositions at depth "
                f"{node.depth}; target out of reach for now",
            )
            self.log(
                f"  {node.name}: "
                + ("retired" if retired else "parked (open problem)")
                + " (decomposition budget exhausted)"
            )
            return
        run = self._manager().decompose(node, escalation)
        self.store.log(
            "manager",
            "decompose",
            node.id,
            ok=run.ok,
            reason=run.reason,
            result=run.result,
            turns=run.turns,
        )
        result = run.result or {}
        self.kb.memory.record_attempt(
            kind="decompose",
            outcome=result.get("outcome") or ("failed" if not run.ok else "no_action"),
            node=self.store.get(node.id) or node,
            agent="manager",
            model=self.cfg.manager.model,
            effort=self.cfg.manager.effort,
            channel="decision",
            approach=result.get("summary", ""),
            turns=run.turns,
            elapsed=run.elapsed,
            meta={"added": result.get("added") or [], "events": list(run.events),
                  "escalation": (escalation or {}).get("plan", ""), "topic": node.topic},
        )
        meta = dict((self.store.get(node.id) or node).meta)
        meta["decompositions"] = splits + 1
        if not _update_unless_proved(self.store, node.id, meta=meta):
            return
        fresh = self.store.get(node.id)
        if fresh and fresh.status == "stuck" and not fresh.meta.get("parked"):
            # The manager added lemmas but left the node stuck: put it back in the
            # queue -- `ready_to_prove` will hold it until the lemmas are proved.
            _update_unless_proved(self.store, node.id, status="stated", attempts=0)
        added = (run.result or {}).get("added") or []
        self.log(
            f"  manager: {(run.result or {}).get('outcome','?')}; "
            f"added {len(added)} lemma(s)"
        )
        self._absorb_direction(run.result)

    def open_problems_for(self, topic: str) -> str:
        """The open entries of the list in this topic, most promising first."""
        items = self.problems.all(status="open", topic=topic)
        items.sort(key=lambda p: (-(p.tractability * p.interest), -p.found_at))
        lines = []
        for p in items[: self.cfg.open_problems_in_prompt]:
            src = p.cite()
            lines.append(
                f"- {p.ref} ({p.origin}; tractability {p.tractability}/5, "
                f"interest {p.interest}/5; {src})\n"
                f"  {p.title}: {p.statement}\n"
                f"  In Lean: {p.formalization or '(no note)'}"
            )
        return "\n".join(lines)

    def run_proposer(self, day: str = "", research: bool = False) -> int:
        """A batch of statements in one topic. The questions the Referee approves
        go to review (kb/candidates.py); without Claude Code to review them
        they are adopted into the open-problem list at once."""
        topic = self.pick_research_topic() if research else self.pick_topic()
        blurb = self.topic_blurb(topic)
        existing = self.retrieval.kb_index(topic=topic, status="proved", limit=120)
        frontier = "\n".join(
            f"- {n.name}: {n.informal.strip()[:120]}"
            for n in self.store.nodes(
                status=["stated", "proving", "stuck"], topic=topic
            )
        )
        self.log(f"  proposer -> {blurb['domain']}/{topic}")
        proposer = self._proposer()
        # A daily run tags what it posed, so the day's report can find it.
        proposer._daily = day
        run = proposer.propose(
            coverage=self.coverage_report(),
            existing=existing,
            frontier=frontier,
            batch=self.cfg.propose_batch,
            guidance=self.state.guidance,
            open_problems=self.open_problems_for(topic),
            paper_results=self.paper_results_for(topic),
            pitch_only=True,
            **blurb,
        )
        refs = (run.result or {}).get("candidates") or []
        # What the Referee refused never got here. What it approved goes up to
        # Claude Code's inbox, which adopts or drops it; without Claude Code the
        # Referee's approval adopts it.
        if refs:
            from .kb.inbox import Inbox
            cands = Candidates(self.store)
            for ref in refs:
                c = cands.get(ref)
                if c is None or c.status != "pending":
                    continue
                if self.cfg.claude_code:
                    review = c.meta.get("review") or {}
                    Inbox(self.store).add(
                        "review_question", c.ref, title=c.name, from_agent="referee",
                        why=f"approved by the Referee (score {review.get('score', '?')}): "
                            f"{review.get('comment', '')}"[:600])
                    self.log(f"  {ref}: approved by the Referee; to Claude Code's inbox")
                else:
                    self.log(f"  {ref} adopted as {cands.adopt(c, by='the referee').ref}")
        self.store.log(
            "proposer",
            "batch",
            None,
            topic=topic,
            domain=blurb["domain"],
            ok=run.ok,
            reason=run.reason,
            result=run.result,
            turns=run.turns,
        )
        self.state.last_topics.append(topic)
        del self.state.last_topics[:-10]
        n = len((run.result or {}).get("accepted", []))
        self.log(f"  proposer: {n} new statement(s) in {topic} ({run.turns} turns)")
        return n

    def run_triage(self) -> None:
        candidates = [
            n
            for n in self.store.nodes(status=["stated", "proved"], domains=self.domains)
            if not n.meta.get("reviewed")
        ][: self.cfg.triage_batch]
        if not candidates:
            return
        self.log(f"  manager -> triage ({len(candidates)} node(s))")
        run = self._manager().triage(candidates, self.coverage_report())
        for n in candidates:
            cur = self.store.get(n.id)
            if cur and cur.status != "rejected":
                meta = dict(cur.meta)
                meta["reviewed"] = True
                self.store.update(n.id, meta=meta)
        self.store.log(
            "manager",
            "triage",
            None,
            ok=run.ok,
            result=run.result,
            reviewed=[n.name for n in candidates],
        )
        self._absorb_direction(run.result)

    def run_direct(self) -> None:
        recent = "\n".join(
            f"- {r['kind']} {r['agent']} {r['payload'][:160]}"
            for r in self.store.conn.execute(
                "SELECT agent, kind, payload FROM events WHERE kind IN "
                "('node_proved','node_rejected','decompose','batch') "
                "ORDER BY id DESC LIMIT 25"
            )
        )
        self.log("  manager -> direction")
        run = self._manager().direct(self.coverage_report(), recent)
        self.store.log("manager", "direct", None, ok=run.ok, result=run.result)
        self._absorb_direction(run.result)

    def _absorb_direction(self, result: dict | None) -> None:
        if not result:
            return
        if result.get("focus_topic") and not self.state.topic_pinned:
            valid = {t["name"] for t in self.store.topics(self.domains)}
            if result["focus_topic"] in valid:
                self.state.focus_topic = result["focus_topic"]
        if result.get("guidance"):
            self.state.guidance = result["guidance"][:2000]

    # ------------------------------------------------------------- main loop
    def _budget_exhausted(self) -> str | None:
        c = self.cfg
        if c.max_iterations and self.state.iteration >= c.max_iterations:
            return f"iteration limit ({c.max_iterations})"
        if c.max_cost_usd and self.state.cost >= c.max_cost_usd:
            return f"cost limit (${c.max_cost_usd:.2f})"
        if c.time_budget_s and time.time() - self.state.started >= c.time_budget_s:
            return f"time limit ({c.time_budget_s:.0f}s)"
        return None

    def install_signal_handlers(self) -> None:
        def handler(signum, frame):
            if on_signal is not None:
                on_signal(signum)
            if self.state.stop:
                raise KeyboardInterrupt
            self.state.stop = True
            self.log(
                "\n[stopping after the current step -- press Ctrl-C again to abort]"
            )

        try:
            signal.signal(signal.SIGINT, handler)
            signal.signal(signal.SIGTERM, handler)
        except ValueError:
            pass  # not on the main thread

    def loop(self) -> None:
        self.env.ensure_ready()
        self.log("warming the Lean environment (import Mathlib takes ~90s once)...")
        warm = self.env.elaborate("example : True := trivial")
        if not warm.ok:
            raise RuntimeError("Lean environment is not usable:\n" + warm.report())
        self.log(f"Lean ready. domains: {', '.join(self.domains)}")
        self.log(f"{self.store.stats()}")

        while not self.state.stop:
            reason = self._budget_exhausted()
            if reason:
                self.log(f"stopping: {reason}")
                break
            self.state.iteration += 1
            it = self.state.iteration
            stats = self.store.stats()["counts"]
            self.log(
                f"\n=== iteration {it} | proved {stats.get('proved',0)} "
                f"stated {stats.get('stated',0)} stuck {stats.get('stuck',0)} "
                f"rejected {stats.get('rejected',0)} | ${self.state.cost:.2f} ==="
            )
            try:
                self.step()
            except KeyboardInterrupt:
                raise
            except Exception as e:  # one bad iteration must not end the run
                self.log(f"!! iteration {it} failed: {type(e).__name__}: {e}")
                self.store.log("orchestrator", "iteration_error", None, error=str(e))
                time.sleep(5)

        self.log(
            f"\nfinished after {self.state.iteration} iteration(s), "
            f"${self.state.cost:.2f}. {self.store.stats()}"
        )
        self.env.shutdown()

    def step(self) -> None:
        cfg = self.cfg
        it = self.state.iteration

        if it % cfg.direct_every == 0:
            self.run_direct()
        if it % cfg.triage_every == 0:
            self.run_triage()

        ready = [
            n
            for n in self.store.ready_to_prove(domains=self.domains)
            if n.id not in self._claimed
        ]
        if len(ready) < max(1, cfg.frontier_target // 3) or not ready:
            self.run_proposer()
            ready = [
                n
                for n in self.store.ready_to_prove(domains=self.domains)
                if n.id not in self._claimed
            ]

        if not ready:
            # Everything open is blocked behind unproved dependencies, or the
            # proposer produced nothing. Ask the manager to unblock the graph
            # rather than spinning on an empty queue.
            self.state.idle_rounds += 1
            self.log(f"  nothing provable (idle round {self.state.idle_rounds})")
            if self.state.idle_rounds >= 3:
                self.state.idle_rounds = 0
                self.run_direct()
            else:
                time.sleep(5)
            return
        self.state.idle_rounds = 0

        batch = ready[: max(1, cfg.workers)]
        if len(batch) == 1 or cfg.workers == 1:
            node = batch[0]
            if self._claim(node):
                try:
                    self.run_prover(node)
                finally:
                    self._release(node)
            return

        claimed = [n for n in batch if self._claim(n)]
        try:
            with ThreadPoolExecutor(max_workers=cfg.workers) as pool:
                futures = {pool.submit(self.run_prover, n): n for n in claimed}
                for f in as_completed(futures):
                    f.result()
        finally:
            for n in claimed:
                self._release(n)
