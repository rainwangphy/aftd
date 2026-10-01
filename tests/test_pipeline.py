"""End-to-end wiring test: scripted agents, real Lean.

The LLM is replaced by a fixed script of tool calls, but everything else -- the
store, the DAG, the REPL, the axiom check, the file materialisation -- is the
real thing. Run with `python3 tests/test_pipeline.py` (needs the Lean project;
does not need an API key).
"""

from __future__ import annotations

import shutil
import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config, ModelSpec
from aftd.kb import KnowledgeBase
from aftd.lean import LeanEnv
from aftd.llm import LLM, Reply
from aftd.retrieval import Retrieval
from aftd.store import Store
from aftd.agents.proposer import Proposer
from aftd.agents.prover import Prover


class _Block(types.SimpleNamespace):
    pass


def tool_use(name: str, inp: dict, i: int = 0) -> _Block:
    return _Block(type="tool_use", id=f"tu_{name}_{i}", name=name, input=inp)


def text(t: str) -> _Block:
    return _Block(type="text", text=t)


class ScriptedLLM(LLM):
    """Replays a list of content-block lists, one per turn."""

    def __init__(self, script):
        self.script = list(script)
        self.calls = 0
        self.log = lambda m: None
        self.on_usage = lambda *a: None

    def call(self, **kw):
        if not self.script:
            raise AssertionError("scripted LLM ran out of turns")
        content = self.script.pop(0)
        self.calls += 1
        usage = types.SimpleNamespace(
            input_tokens=0,
            output_tokens=0,
            cache_read_input_tokens=0,
            cache_creation_input_tokens=0,
        )
        msg = types.SimpleNamespace(
            content=content, stop_reason="tool_use", usage=usage
        )
        return Reply(
            message=msg,
            text="".join(b.text for b in content if b.type == "text"),
            tool_uses=[b for b in content if b.type == "tool_use"],
            stop_reason="tool_use",
            usage=usage,
        )


FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(
        ("  PASS  " if cond else "  FAIL  ")
        + label
        + (f"   {detail}" if detail and not cond else "")
    )
    if not cond:
        FAILS += 1


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-test-"))
    cfg = Config.load()
    cfg.db_path = tmp / "kb.sqlite3"
    cfg.workers = 1
    # The modules go to a temporary directory, outside the Lean project, where
    # `lake build` cannot see them; the offline gate has its own test.
    cfg.offline_gate = False
    store = Store(cfg.db_path)
    store.upsert_topic(
        "computability",
        domain="tcs",
        title="Computability",
        description="test topic",
        target=5,
    )

    kb_holder: dict = {}
    env = LeanEnv(
        cfg,
        committed_log=lambda: kb_holder["kb"].committed_log(),
        log=lambda m: print("   [lean]", m),
    )
    kb = KnowledgeBase(cfg, store, env)
    kb_holder["kb"] = kb
    retrieval = Retrieval(env, store)
    spec = ModelSpec()

    # Keep generated modules out of the real project tree.
    real_kb_dir = env.kb_dir
    env.kb_dir = tmp / "Kb"
    env.kb_dir.mkdir(parents=True, exist_ok=True)
    env.regenerate_root = lambda names: Path(tmp / "root.lean")  # type: ignore

    print("\n[1] Lean environment (this warms the REPL, ~90s)")
    warm = env.elaborate("example : True := trivial")
    check("REPL elaborates", warm.ok, warm.report())

    print("\n[2] Proposer inserts a type-checked statement")
    proposer = Proposer(
        cfg,
        spec,
        ScriptedLLM(
            [
                [
                    text("Checking the statement first."),
                    tool_use(
                        "check_statement",
                        {
                            "name": "aftd_test_len_append",
                            "statement": "theorem aftd_test_len_append (xs ys : List Nat) : "
                            "(xs ++ ys).length = xs.length + ys.length",
                        },
                    ),
                ],
                [
                    tool_use(
                        "submit_statements",
                        {
                            "statements": [
                                {
                                    "name": "aftd_test_len_append",
                                    "kind": "theorem",
                                    "informal": "The length of a concatenation is the sum of the lengths.",
                                    "doc": "Length of an append.",
                                    "statement": "theorem aftd_test_len_append (xs ys : List Nat) : "
                                    "(xs ++ ys).length = xs.length + ys.length",
                                    "difficulty": "easy",
                                    "interest": 2,
                                }
                            ],
                            "notes": "test",
                        },
                    )
                ],
            ]
        ),
        store,
        kb,
        retrieval,
    )
    proposer._topic = "computability"
    run = proposer.run("propose", max_turns=5)
    node = store.by_name("aftd_test_len_append")
    check("proposer run completed", run.ok, run.reason)
    check(
        "node created with status 'stated'",
        node is not None and node.status == "stated",
        str(node and node.status),
    )

    print("\n[3] Prover: a wrong proof is rejected, a correct one is accepted")
    prover = Prover(
        cfg,
        spec,
        ScriptedLLM(
            [
                [tool_use("submit_proof", {"proof": ":= by rfl"})],  # wrong
                [tool_use("submit_proof", {"proof": ":= by sorry"})],  # sorry
                [tool_use("submit_proof", {"proof": ":= by simp"})],  # right
            ]
        ),
        store,
        kb,
        retrieval,
    )
    run = prover.prove(node)
    node = store.by_name("aftd_test_len_append")
    check(
        "prover reached a verified proof",
        run.ok and (run.result or {}).get("kind") == "proved",
        run.reason,
    )
    check(
        "node is proved",
        node is not None and node.status == "proved",
        str(node and node.status),
    )
    check(
        "axioms recorded and trusted",
        node is not None and "sorryAx" not in (node.axioms or ""),
        str(node and node.axioms),
    )
    check(
        "three submissions were attempted (2 rejected, 1 accepted)",
        sum(1 for c in run.tool_calls if c[0] == "submit_proof") == 3,
        str(run.tool_calls),
    )

    print("\n[4] `sorry` can never be accepted")
    n2 = kb.add_declaration(
        name="aftd_test_sorry_guard",
        kind="theorem",
        topic="computability",
        statement="theorem aftd_test_sorry_guard (n : Nat) : n + 0 = n",
        informal="guard",
    ).node
    bad = kb.verify_proof(n2, ":= by sorry")
    check("sorry proof is not verified", not bad.verified)
    check("accept_proof refuses it", kb.accept_proof(n2, ":= by sorry") is False)

    print("\n[5] An axiom smuggled into the proof is rejected")
    res = kb.verify_proof(
        n2, ":= by exact aftd_cheat n", helpers="axiom aftd_cheat (n : Nat) : n + 0 = n"
    )
    check(
        "banned construct caught before Lean runs",
        not res.ok,
        "; ".join(d.text for d in res.diagnostics),
    )

    print("\n[6] A proved node is visible to a dependent node")
    dep = kb.add_declaration(
        name="aftd_test_uses_len",
        kind="theorem",
        topic="computability",
        statement="theorem aftd_test_uses_len (xs : List Nat) : "
        "(xs ++ xs).length = xs.length + xs.length",
        informal="uses the previous lemma",
        depends_on=["aftd_test_len_append"],
    )
    check("dependent node created", dep.ok, dep.reason)
    if dep.ok and dep.node:
        r = kb.verify_proof(dep.node, ":= by exact aftd_test_len_append xs xs")
        check("dependency is in scope in the REPL", r.verified, r.report())
        check(
            "edge recorded in the DAG",
            [d.name for d in store.direct_deps(dep.node.id)]
            == ["aftd_test_len_append"],
        )
        check(
            "node with all dependencies proved is queued as ready",
            dep.node.id in {n.id for n in store.ready_to_prove()},
        )

    print("\n[7] Cycles are refused")
    a = store.by_name("aftd_test_len_append")
    b = dep.node
    try:
        store.add_edge(b.id, a.id)
        check("cycle refused", False)
    except ValueError:
        check("cycle refused", True)

    print("\n[8] Lean module files were materialised")
    p = env.node_path("aftd_test_len_append")
    check("module file written", p.exists(), str(p))
    if p.exists():
        check("module file contains the real proof", "simp" in p.read_text())

    env.shutdown()
    shutil.rmtree(tmp, ignore_errors=True)
    env.kb_dir = real_kb_dir
    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
