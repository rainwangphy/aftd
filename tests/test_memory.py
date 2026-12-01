"""Long-term memory: a statement that failed is recognised under any name,
refused or let back in by rule, and every attempt leaves a record.

Run with `python3 tests/test_memory.py` (no Lean, no API key: the environment
is a stub that accepts what it is told to).
"""

from __future__ import annotations

import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.agents.base import Agent, Tool, ToolOutcome
from aftd.config import Config
from aftd.kb import KnowledgeBase, Store
from aftd.kb.memory import Memory, classify_reason
from aftd.lean import CheckResult, declared_names
from aftd.lean.source import canonical_statement, negation_prop, statement_fingerprint

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + ("" if cond else f"   {detail}"))
    if not cond:
        FAILS += 1


class StubEnv:
    """Accepts everything; a proof is verified unless told otherwise."""

    def __init__(self):
        self.verified = True
        self.elab: dict[str, str] = {}  # statement substring -> elaborated type
        self.probe = None  # what trivial_probe answers
        self.files: set[str] = set()

    def elaborate(self, src, **kw):
        names = declared_names(src)
        return CheckResult(ok=True, verified=self.verified,
                           axioms={n: ["propext"] for n in names})

    def name_is_free(self, name):
        return True

    def elaborated_type(self, statement):
        for k, v in self.elab.items():
            if k in statement:
                return v
        return ""

    def trivial_probe(self, statement, heartbeats=0):
        return self.probe

    def node_module(self, name):
        return f"AFTD.Kb.{name}"

    def write_node_file(self, node, deps):
        self.files.add(node.name)

    def remove_node_file(self, name):
        self.files.discard(name)

    def regenerate_root(self, names):
        pass

    def lake_build_batched(self, target, timeout=None):
        return self.lake_build([target], timeout)

    def lake_build(self, targets, timeout=None):
        return True, "ok"


def main() -> int:
    tmp = Path(tempfile.mkdtemp())

    print("[1] the same statement under another name is the same statement")
    a = "theorem foo (n : ℕ) (h : 2 < n) : ∀ m, m + n = n + m"
    b = "lemma   bar (k : ℕ) (hk : 2 < k) : ∀ j, j + k = k + j  -- renamed"
    c = "theorem baz (n : ℕ) (h : 3 < n) : ∀ m, m + n = n + m"
    check("renamed declaration and binders: equal", statement_fingerprint("theorem", a)
          == statement_fingerprint("theorem", b), canonical_statement(b))
    check("a different constant: different", statement_fingerprint("theorem", a)
          != statement_fingerprint("theorem", c))
    check("a type ascription is not a binder",
          "Nat.succ" in canonical_statement("theorem q (x : ℕ) : (Nat.succ x : ℕ) = x + 1"))
    check("a definition's body counts",
          statement_fingerprint("def", "def f : ℕ", ":= 1") != statement_fingerprint("def", "def f : ℕ", ":= 2"))
    check("dot notation on a binder follows the rename",
          statement_fingerprint("theorem", "theorem t (s : Finset ℕ) : s.card = s.card")
          == statement_fingerprint("theorem", "theorem u (A : Finset ℕ) : A.card = A.card"))
    prefix, prop = negation_prop("open Nat in theorem t (n : ℕ) (h : 2 < n) : P n")
    check("the negation quantifies the binders", prop == "¬ (∀ (n : ℕ) (h : 2 < n), P n)", prop)
    check("prefix commands are kept apart", prefix == "open Nat in", prefix)
    let_statement = ("theorem local_bindings (n : ℕ) :\n"
                     "    let x := n\n"
                     "    let y := x + 1\n"
                     "    y < n")
    _, let_prop = negation_prop(let_statement)
    check("multiline local bindings keep their relative layout",
          let_prop == ("¬ (∀ (n : ℕ),\n"
                       "    let x := n\n"
                       "    let y := x + 1\n"
                       "    y < n\n)"), let_prop)
    _, closed_let = negation_prop("theorem local_closed :\n    let x := 0\n    x > 0")
    check("closed multiline local bindings keep their layout",
          closed_let == "¬ (\n    let x := 0\n    x > 0\n)", closed_let)
    quoted = 'theorem local_text (n : ℕ) :\n    let x := "first\n      second"\n    x = x'
    _, quoted_prop = negation_prop(quoted)
    check("multiline quoted content is unchanged", '"first\n      second"' in quoted_prop,
          quoted_prop)
    check("free-text reasons classify", classify_reason("retired after 2 decompositions at depth 1; "
          "target out of reach for now") == "out_of_reach" and
          classify_reason("OFFLINE BUILD REJECTED: ...") == "")

    print("\n[2] a retired statement does not come back as `foo_v2`")
    store = Store(tmp / "kb.sqlite3")
    store.upsert_topic("t", domain="tcs")
    env = StubEnv()
    env.root = tmp
    cfg = Config()
    kb = KnowledgeBase(cfg, store, env)

    def add(name, stmt, **kw):
        kw.setdefault("topic", "t")
        kw.setdefault("kind", "theorem")
        return kb.add_declaration(name=name, statement=stmt, **kw)

    r = add("foo", a, origin="proposer")
    check("first time in", r.ok, r.reason)
    kb.reject(r.node, "false: counterexample at n = 3", agent="manager")
    row = kb.memory.get(statement_fingerprint("theorem", a))
    check("the retirement is remembered as a verdict", row and row["verdict"] == "false_claimed", str(row))
    r2 = add("foo_v2", b, origin="proposer")
    check("renamed, alpha-renamed: refused", not r2.ok and "memory" in r2.reason, r2.reason)
    check("the refusal says what would allow a retry", "retried after" in r2.reason, r2.reason)
    r3 = add("foo", a, origin="proposer")
    check("the retired name itself is refused, with why", not r3.ok and "retired" in r3.reason, r3.reason)
    blocked = store.conn.execute(
        "SELECT COUNT(*) FROM attempts WHERE outcome='blocked'").fetchone()[0]
    check("the refused repeat is counted", blocked >= 1)
    r4 = add("foo_claude", b.replace("bar", "foo_claude"), origin="operator:claude")
    check("a stronger prover may take it on", r4.ok, r4.reason)
    check("and the node says it is a retry", r4.ok and r4.node.meta.get("retry_of"))
    check("the retry is counted", kb.memory.get(row["fingerprint"])["retries"] == 1)
    r5 = add("FooClaude", "theorem FooClaude (n : ℕ) : n = n", origin="operator:claude")
    check("a name sharing a live node's Lean module is refused",
          not r5.ok and "foo_claude" in r5.reason, r5.reason)

    print("\n[3] a final verdict holds even for Claude Code, unless overridden")
    v = "theorem vac (n : ℕ) (h : n < 0) : n = 7"
    r = add("vac", v, origin="proposer")
    kb.reject(r.node, "vacuous: no natural number is negative", verdict="vacuous")
    r = add("vac2", v.replace("vac", "vac2"), origin="operator:claude")
    check("vacuous: refused to everyone", not r.ok and "vacuous" in r.reason, r.reason)
    r = add("vac3", v.replace("vac", "vac3"), origin="operator:claude",
            override_memory="restated with a meaningful hypothesis next")
    check("an override goes past it", r.ok, r.reason)
    check("and is recorded on the node", r.ok and r.node.meta.get("memory_override"))

    print("\n[4] out of reach comes back when what it needed is proved")
    hard = "theorem hard (n : ℕ) : n * 0 = 0"
    r = add("hard", hard, origin="proposer")
    hard_node = r.node
    kb.memory.record_attempt(kind="prove", outcome="decomposed", node=hard_node, agent="prover",
                             approach="induction on n; the step needs mul_zero_aux",
                             lemmas_wanted=["mul_zero_aux"],
                             meta={"ruled_out": ["simp alone loops"], "stuck_at": "succ case"})
    kb.reject(hard_node, "retired after 2 decompositions at depth 0; target out of reach for now")
    r = add("hard_again", hard.replace("hard", "hard_again"), origin="proposer")
    check("refused while nothing has changed", not r.ok and "out of reach" in r.reason, r.reason)
    check("the refusal carries the earlier approach", "mul_zero_aux" in r.reason, r.reason)
    aux = store.add_node(name="mul_zero_aux", kind="theorem", topic="t",
                         statement="theorem mul_zero_aux : True", status="proved")
    check("the lemma counts as related progress",
          "mul_zero_aux" in kb.memory.related_progress(kb.memory.get(statement_fingerprint("theorem", hard))))
    r = add("hard_again", hard.replace("hard", "hard_again"), origin="proposer")
    check("let back in once the wanted lemma is proved", r.ok, r.reason)
    ctx = kb.prover_context(r.node)
    check("the retry's prover sees the earlier approach", "mul_zero_aux" in ctx, ctx[:400])
    check("and the routes already ruled out", "simp alone loops" in ctx)
    check("a proof settles the statement", kb.accept_proof(r.node, ":= by simp"))
    check("its verdict no longer blocks",
          kb.memory.lookup(statement_fingerprint("theorem", hard)) is None)

    print("\n[5] a statement already in the knowledge base is not added twice")
    r = add("live", "theorem live (x : ℕ) : x ≤ x + 1", origin="proposer")
    r2 = add("live_copy", "theorem live_copy (y : ℕ) : y ≤ y + 1", origin="proposer")
    check("same statement, live under another name: refused",
          not r2.ok and "`live`" in r2.reason, r2.reason)
    env.elab = {"dvd_a": "∀ (a b : Nat), @Dvd.dvd Nat _ a b", "dvd_b": "∀ (a b : Nat), @Dvd.dvd Nat _ a b"}
    r = add("dvd_a", "theorem dvd_a (a b : ℕ) : a ∣ b", origin="proposer")
    r2 = add("dvd_b", "theorem dvd_b (a b : ℕ) : Dvd.dvd a b", origin="proposer")
    check("same elaborated type, different notation: refused", r.ok and not r2.ok, r2.reason)
    env.elab = {}
    imp = {"lean_from": {"repo": "x"}, "provenance": "literature", "source": "x"}
    r2 = add("live_theirs", "theorem live_theirs (z : ℕ) : z ≤ z + 1", origin="operator:import",
             meta=dict(imp))
    check("an imported declaration that reads like ours goes in: it is theirs to have twice",
          r2.ok and r2.node.meta.get("same_statement_as") == "live", r2.reason)

    print("\n[6] a refutation proved in Lean settles the statement as false")
    fls = "theorem fls (n : ℕ) : n < 5"
    r = add("fls", fls, origin="proposer")
    res = kb.add_refutation(r.node, ":= by intro h; exact absurd (h 7) (by decide)",
                            "n = 7", origin="prover")
    check("the refutation is in and proved", res.ok and res.node.status == "proved", res.reason)
    check("its statement is the negation of the original",
          res.ok and "¬ (∀ (n : ℕ), n < 5)" in res.node.statement, res.node.statement if res.node else "")
    check("the original is retired", store.by_name("fls").status == "rejected")
    row = kb.memory.get(statement_fingerprint("theorem", fls))
    check("and remembered as disproved", row and row["verdict"] == "disproved", str(row))
    r = add("fls2", fls.replace("fls", "fls2"), origin="operator:claude")
    check("a disproved statement is refused even to Claude Code", not r.ok, r.reason)

    from aftd.kb.open_problems import OpenProblems
    ops = OpenProblems(store)
    entry = ops.add(title="A guess about n", statement="s " * 20, origin="proposed",
                    topic="t", rationale="extends a theorem")
    op_meta = {"open_problem_id": entry.id, "open_problem": True, "provenance": "original"}
    guess = add("guess", "theorem guess (n : ℕ) : n < 9", origin="operator:claude",
                meta={**op_meta, "open_problem_role": "statement"})
    ops.link(entry.id, "guess", "statement")
    neg = add("not_guess", "theorem not_guess : ¬ ∀ n : ℕ, n < 9", origin="operator:claude",
              meta={**op_meta, "open_problem_role": "negation"})
    ops.link(entry.id, "not_guess", "negation")
    check("an entry's negation, proved", kb.accept_proof(neg.node, ":= by intro h; exact absurd (h 9) (by decide)"))
    g = store.by_name("guess")
    check("takes the entry's own statement out of the queue, as disproved",
          g.status == "stuck" and g.meta.get("parked") and g.meta.get("disproved_by") == "not_guess",
          f"{g.status} {g.meta}")
    check("and the entry is settled", ops.effective_status(ops.get(entry.id)) == "settled_in_lean")
    defn = add("count_of", "def count_of (n : ℕ) : ℕ", kind="def", origin="operator:claude",
               body=":= n", meta={**op_meta, "open_problem_role": "statement"})
    other = ops.add(title="What is count_of n", statement="s " * 21, origin="proposed",
                    topic="t", rationale="extends a theorem")
    ops.link(other.id, "count_of", "statement")
    check("a definition linked as the statement does not settle its entry",
          defn.ok and store.by_name("count_of").status == "proved"
          and ops.effective_status(ops.get(other.id)) == "formalized",
          ops.effective_status(ops.get(other.id)))

    print("\n[7] the triviality probe")
    env.probe = ("duplicate_of", "Nat.le_succ", ":= by exact Nat.le_succ n")
    r = add("orig_dup", "theorem orig_dup (n : ℕ) : n ≤ n.succ", origin="proposer",
            meta={"provenance": "original"})
    check("an original that exact? finds in Mathlib is refused",
          not r.ok and "Nat.le_succ" in r.reason, r.reason)
    check("and remembered as a duplicate",
          kb.memory.get(statement_fingerprint("theorem", "theorem orig_dup (n : ℕ) : n ≤ n.succ"))["verdict"]
          == "duplicate_of")
    env.probe = ("trivial", "closed by a fixed automation combinator", ":= by simp")
    r = add("lit_easy", "theorem lit_easy (n : ℕ) : n + 0 = n", origin="proposer",
            meta={"provenance": "literature", "source": "folklore"})
    check("a trivial literature transcription goes in proved", r.ok and r.node.status == "proved", r.reason)
    r = add("orig_triv", "theorem orig_triv (n : ℕ) : 0 + n = n", origin="proposer",
            meta={"provenance": "original"})
    check("a trivial original is refused", not r.ok and "not a research statement" in r.reason, r.reason)
    r = add("lemma_triv", "theorem lemma_triv (n : ℕ) : n * 1 = n", origin="manager",
            meta={"provenance": "lemma"})
    check("a lemma is not probed", r.ok and r.node.status == "stated", r.reason)
    env.probe = None
    print("\n[7b] the reuse probe: an existing result closes a new lemma")
    base = add("probe_cost_bound_base", "theorem probe_cost_bound_base (n k : ℕ) (h : k ≤ n) : "
               "probe_cost n k ≤ probe_cost n n", origin="manager", meta={"provenance": "lemma"})
    store.update(base.node.id, status="proved")
    env.closes_by = lambda st, tac, hb=0: "probe_cost_bound_base" in tac and "≤ probe_cost n n" in st
    r = add("probe_cost_bound_copy", "theorem probe_cost_bound_copy (n k : ℕ) (h : k < n + 1) : "
            "probe_cost n k ≤ probe_cost n n", origin="manager", meta={"provenance": "lemma"})
    check("a near-copy of a proved theorem goes in proved, by it",
          r.ok and r.node.status == "proved" and r.node.meta.get("reused_from") == "probe_cost_bound_base",
          f"{r.reason} {r.node.status if r.node else ''} {r.node.meta if r.node else ''}")
    r = add("probe_cost_other", "theorem probe_cost_other (n k : ℕ) (h : k ≤ n) : "
            "probe_cost n k ≤ 2 * probe_cost n k", origin="manager", meta={"provenance": "lemma"})
    check("one it does not close stays to prove", r.ok and r.node.status == "stated", r.reason)
    import time as _t
    t0 = _t.time()
    gen = add("probe_cost_twice_general", "theorem probe_cost_twice_general (n k : ℕ) : "
              "probe_cost n k ≤ 2 * probe_cost n k", origin="manager", meta={"provenance": "lemma"})
    env.closes_by = lambda st, tac, hb=0: "probe_cost_twice_general" in tac and "probe_cost_other" in st
    store.update(gen.node.id, status="proved")
    hits = kb.reuse_sweep(t0 - 1)
    check("a theorem proved later closes the similar statement still to prove",
          ("probe_cost_other", "probe_cost_twice_general") in hits
          and store.by_name("probe_cost_other").status == "proved", str(hits))
    del env.closes_by
    env.probe = ("duplicate_of", "Nat.le_succ", ":= by exact Nat.le_succ n")
    r = add("imp_dup", "theorem imp_dup (k : ℕ) : k ≤ k + 1 + 0", origin="operator:import",
            meta=dict(imp))
    check("an import is not probed, even when exact? would find it", r.ok, r.reason)
    env.probe = None
    oor = "theorem oor (n : ℕ) : n ≤ n ^ 2"
    r = add("oor", oor, origin="proposer")
    kb.reject(r.node, "retired after 2 decompositions at depth 0; target out of reach for now")
    r = add("oor_ours", oor.replace("oor", "oor_ours"), origin="proposer")
    check("out of reach: refused to the agents", not r.ok, r.reason)
    r = add("oor_theirs", oor.replace("oor", "oor_theirs"), origin="operator:import",
            meta=dict(imp))
    check("memory does not refuse an import: its proof is its evidence", r.ok, r.reason)

    print("\n[8] a run that runs out of turns still leaves its record")

    class Msg:
        def __init__(self, content):
            self.content = content

    class TU:
        def __init__(self, name, inp):
            self.name, self.input, self.id = name, inp, f"tu_{name}"

    class FakeLLM:
        def __init__(self):
            self.offered: list[list[str]] = []

        def call(self, *, spec, system, messages, tools=None, agent="?", max_retries=5):
            names = [t["name"] for t in tools or []]
            self.offered.append(names)
            if names == ["record_attempt"]:
                tu = TU("record_attempt", {"approach": "tried strong induction", "stuck_at": "base case"})
            else:
                tu = TU("look", {})
            return types.SimpleNamespace(message=Msg([]), text="", tool_uses=[tu],
                                         stop_reason="tool_use", usage=None)

    got = {}

    class Toy(Agent):
        name = "toy"

        def system_prompt(self):
            return "toy"

        def tools(self):
            return [Tool("look", "look", {"type": "object"}, lambda a: ToolOutcome("nothing")),
                    Tool("submit_x", "end", {"type": "object"}, lambda a: ToolOutcome("", done=True))]

        def debrief_tool(self):
            return Tool("record_attempt", "r", {"type": "object"},
                        lambda a: got.update(a) or ToolOutcome("ok"))

    llm = FakeLLM()
    run = Toy(cfg, cfg.prover, llm, store).run("go", max_turns=3)
    check("the budget runs out", not run.ok and "budget" in run.reason)
    check("one more call offers only the debrief tool", llm.offered[-1] == ["record_attempt"], str(llm.offered))
    check("and what it says is kept", got.get("stuck_at") == "base case", str(got))
    check("the run knows its raw trail", run.events[1] >= run.events[0] > 0, str(run.events))

    print("\n[9] memory holds more than the knowledge base")
    mem = kb.memory
    mem.record_attempt(kind="experiment", outcome="ok", agent="proposer", channel="toy_example",
                       approach="does f(n) = n^2 + n + 41 stay prime for n < 40?",
                       meta={"code": "#eval (List.range 40).all (fun n => Nat.Prime (n^2+n+41))",
                             "output": "true", "topic": "t"})
    out = mem.search_all("41")
    check("experiments are searchable, with their output", "toy_example" in out and "true" in out, out)
    out = mem.search_all("mul_zero_aux")
    check("approaches of attempts are searchable", "induction on n" in out, out)
    check("proved attempts are recorded too",
          any(a["outcome"] == "proved" for a in mem.search_attempts(limit=100)))
    out = mem.search_all("", verdict="disproved")
    check("verdicts are searchable by kind", "fls" in out, out)

    print("\n[10] the backfill carries an older database into memory")
    old = Store(tmp / "old.sqlite3")
    old.upsert_topic("t", domain="tcs")
    n = old.add_node(name="old_one", kind="theorem", topic="t",
                     statement="theorem old_one (n : ℕ) : n = n + 1", status="stated")
    old.log("prover", "attempt", n.id, ok=False, reason="turn budget exhausted (60)", turns=60)
    old.update(n.id, status="rejected", last_error="false: n = 0 is a counterexample")
    old.log("manager", "node_rejected", n.id, name="old_one", reason="false")
    m2 = Memory(cfg, old)
    first = m2.backfill()
    again = m2.backfill()
    check("rejected nodes become verdicts", first["verdicts"] == 1, str(first))
    check("logged attempts become records", first["attempts"] == 2, str(first))
    check("running it again adds nothing", again == {"verdicts": 0, "attempts": 0}, str(again))
    check("nodes got their fingerprints", "fingerprint" in old.get(n.id).meta)

    print("\n[11] the Proposer must say how a near miss differs")
    from aftd.agents.proposer import Proposer

    prop = Proposer.__new__(Proposer)
    prop.kb = kb
    prop._topic = "t"
    it = {"name": "x", "informal": "", "statement": "theorem x (n : ℕ) : n * 0 = 0 ∧ True"}
    store.conn.execute("UPDATE statement_memory SET verdict='out_of_reach', informal='n times zero is zero'"
                       " WHERE names LIKE '%hard%'")
    store.conn.commit()
    why = prop._memory_refusal({**it, "informal": "n times zero is zero"})
    check("a near miss without `avoids` is sent back", "avoids" in why, why)
    why = prop._memory_refusal({**it, "informal": "n times zero is zero",
                                "avoids": "unlike `hard`, this adds a conjunct proved by trivial"})
    check("naming the failed statement lets it through", why == "", why)

    print("\n[12] the scheduler records every attempt, and checks a claim of falsity")
    from aftd.agents.base import AgentRun
    from aftd.orchestrator import Orchestrator, RunState

    orch = Orchestrator.__new__(Orchestrator)
    orch.cfg, orch.store, orch.kb, orch.state = cfg, store, kb, RunState()
    orch.log = lambda m: None
    decomposed = []
    orch.run_manager_decompose = lambda node, esc: decomposed.append(node.name)
    script: list = []

    class FakeProver:
        debrief: dict = {}

        def prove(self, node):
            run, self.debrief = script.pop(0)
            if isinstance(run, Exception):
                raise run
            return run

    orch._prover = lambda: FakeProver()
    p1 = add("sched_one", "theorem sched_one (n : ℕ) : n ^ 2 ≥ n", origin="proposer").node
    script.append((AgentRun(False, reason="turn budget exhausted (60)", turns=60),
                   {"approach": "cases on n, then nlinarith", "ruled_out": ["omega: nonlinear"]}))
    check("a run out of turns is a retry", orch.run_prover(p1) == "retry")
    rec = kb.memory.attempts(node_id=p1.id, kinds=("prove",))[-1]
    check("its approach and ruled-out routes are kept",
          rec["outcome"] == "budget" and rec["meta"]["ruled_out"] == ["omega: nonlinear"], str(rec))
    script.append((RuntimeError("API overloaded"), {}))
    before = store.get(p1.id).attempts
    try:
        orch.run_prover(store.get(p1.id))
    except RuntimeError:
        pass
    check("an infrastructure failure is not counted against the node",
          store.get(p1.id).attempts == before)
    check("but it is recorded", kb.memory.attempts(node_id=p1.id)[-1]["outcome"] == "infra_error")
    p2 = add("sched_false", "theorem sched_false (n : ℕ) : n ^ 2 > n", origin="proposer").node
    script.append((AgentRun(True, result={"kind": "problem", "problem": "false",
                                          "explanation": "n = 0 and n = 1", "refuted_by": ""}),
                   {"approach": "checked small n"}))
    check("a claim of falsity goes to the Manager", orch.run_prover(p2) == "problem"
          and "sched_false" in decomposed)
    neg = store.by_name("not_sched_false")
    check("and its negation is queued to be proved", neg is not None and neg.status == "stated"
          and neg.meta.get("refutes") == "sched_false")

    print("\n[retire] `aftd retire` leaves a verdict, not just a status")
    import argparse
    from aftd import cli
    opened = cli.KnowledgeBase.open
    cli.KnowledgeBase.open = classmethod(lambda c, cfg_, store_, log=None: kb)
    cli.Store = lambda path: store
    try:
        stmt = "theorem ret_vac (n : ℕ) (h : n < 0) (k : ℕ) : n = k"
        node = add("ret_vac", stmt, origin="operator:claude").node
        rc = cli.cmd_retire(argparse.Namespace(name="ret_vac", verdict="vacuous",
                                               reason="vacuous: no natural is negative",
                                               agent="operator:claude"), cfg)
        row = kb.memory.get(statement_fingerprint("theorem", stmt))
        check("retired with its verdict", rc == 0 and store.get(node.id).status == "rejected"
              and row and row["verdict"] == "vacuous", str(row))
        rc = cli.cmd_retire(argparse.Namespace(name="ret_vac", verdict="vacuous",
                                               reason="again", agent="cli"), cfg)
        check("a retired node is not retired twice", rc == 1)

        stmt = "theorem ret_unfaithful (n : ℕ) : n + 4 = 4 + n"
        node = store.add_node(name="ret_unfaithful", kind="theorem", topic="t",
                              statement=stmt, status="stated", meta={"open_problem": True})
        rc = cli.cmd_retire(argparse.Namespace(name=node.name, verdict="unfaithful",
                                               reason="the encoded process permits an invalid step",
                                               agent="operator:claude"), cfg)
        row = kb.memory.get(statement_fingerprint("theorem", stmt))
        gate = kb.memory.check(fingerprint=statement_fingerprint("theorem", stmt), strength="claude")
        check("an unfaithful open-problem transcription is retired and remembered",
              rc == 0 and store.get(node.id).status == "rejected"
              and row and row["verdict"] == "unfaithful", str(row))
        check("its final verdict blocks an automatic stronger-prover retry",
              gate is not None and not gate.allowed, str(gate))

        print("\n[add] a proof for a stated node gets the edges it names")
        env.ensure_ready = env.shutdown = lambda: None
        env.clear_build, env.built = (lambda m: None), (lambda m: True)
        target = add("dep_target", "theorem dep_target : 1 + 1 = 2", origin="operator:claude").node
        rc = cli._add_items([
            {"name": "dep_helper", "kind": "theorem", "topic": "t", "provenance": "lemma",
             "source": "helper for dep_target", "informal": "2 + 2 = 4.",
             "statement": "theorem dep_helper : 2 + 2 = 4", "proof": ":= rfl"},
            {"name": "dep_target", "proof": ":= dep_helper", "depends_on": ["dep_helper"]},
        ], args := argparse.Namespace(daily=False, origin="operator:claude", roundtrip=False,
                                      batch=5, override_memory=""), cfg)
        deps = [d.name for d in store.direct_deps(target.id)]
        check("the edge to a lemma added with it in a batch is recorded",
              rc == 0 and "dep_helper" in deps, str(deps))
        other = add("dep_other", "theorem dep_other : 3 + 3 = 6", origin="operator:claude").node
        rc = cli._add_items([{"name": "dep_other", "proof": ":= rfl",
                              "depends_on": ["no_such_lemma"]}], args, cfg)
        check("an unknown dependency fails the item", rc != 0
              and store.get(other.id).status != "proved")
    finally:
        cli.KnowledgeBase.open = opened
        cli.Store = Store

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
