"""Round-trip gate and paper corpus. No Lean and no API key needed."""

from __future__ import annotations

import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config
from aftd.kb import KnowledgeBase
from aftd.lean import CheckResult
from aftd.lean import binder_names, name_overreach
from aftd.search.literature import Corpus, _detag, _parse_header, _slugify
from aftd.agents.proposer import Proposer
from aftd.agents.roundtrip import RoundTrip
from aftd.kb import Store
from aftd.kb.memory import Memory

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


class ScriptedVerifier:
    """Answers each structured call from a queue of tool inputs.

    The point of the round trip is that the back-translator does not see the
    informal statement, so the fake records what it was shown and the tests
    assert on that.
    """

    def __init__(self, answers):
        self.answers = list(answers)
        self.prompts: list[tuple[str, str]] = []
        self.log = lambda m: None
        self.on_usage = lambda *a: None

    def call(self, *, spec, system, messages, tools=None, agent="?", **kw):
        self.prompts.append((agent, messages[0]["content"]))
        payload = self.answers.pop(0)
        block = types.SimpleNamespace(
            type="tool_use", id="t", name=tools[0]["name"], input=payload
        )
        usage = types.SimpleNamespace(
            input_tokens=0,
            output_tokens=0,
            cache_read_input_tokens=0,
            cache_creation_input_tokens=0,
        )
        msg = types.SimpleNamespace(
            content=[block], stop_reason="tool_use", usage=usage
        )
        return types.SimpleNamespace(
            message=msg,
            text="",
            tool_uses=[block],
            stop_reason="tool_use",
            usage=usage,
        )


def test_local_helper_definitions_reach_both_readers(tmp_path):
    local_helpers = """
namespace LocalTree
def marker : String := "--literal/-"
inductive Branch where
  | leaf | pair (left right : Branch)
def size : Branch → Nat
  | .leaf => 1
  | .pair x y => size x + size y
/-- Caption from the submission. -/
private theorem auxiliary_fact : size .leaf = 1 := rfl
end LocalTree
"""
    llm = ScriptedVerifier([
        {"reading": "A leaf has size one."}, {"verdict": "faithful", "issues": []},
        {"statement": "theorem leaf_size_rt : LocalTree.size .leaf = 1"},
        {"verdict": "equivalent", "issues": []},
    ])
    cfg = Config()
    cfg.roundtrip_forward = True
    cfg.roundtrip_lean_probe = False
    RoundTrip(cfg, llm, Store(tmp_path / "kb.sqlite3")).check(
        name="leaf_size", kind="theorem", helpers=local_helpers,
        lean="theorem leaf_size : LocalTree.size .leaf = 1", informal="A leaf has size one.",
    )
    for reader in ("backtranslate", "formalize"):
        prompt = next(text for agent, text in llm.prompts if agent == reader)
        assert all(part in prompt for part in (
            "namespace LocalTree", "inductive Branch", '"--literal/-"', "def size", "size x + size y",
        ))
        assert "auxiliary_fact" not in prompt
        assert "Caption from the submission" not in prompt


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-rt-"))
    cfg = Config()
    cfg.db_path = tmp / "kb.sqlite3"
    cfg.papers_dir = tmp / "papers"
    # Sections 1-5 exercise the backward direction on its own; section 10 turns
    # the forward one on.
    cfg.roundtrip_forward = False
    store = Store(cfg.db_path)
    store.upsert_topic(
        "computability", domain="tcs", title="C", description="", target=5
    )

    print("\n[1] the back-translator is blind to the informal statement")
    store.add_node(
        name="IsRegular",
        kind="def",
        topic="computability",
        statement="def IsRegular (L : Language Bool) : Prop",
        proof=":= ∃ M : DFA Bool Unit, M.accepts = L",
        informal="L is recognised by some DFA",
        status="proved",
    )
    llm = ScriptedVerifier(
        [
            {"reading": "Every regular language over Bool is finite.", "concerns": []},
            {
                "verdict": "mismatch",
                "issues": [
                    "the claim says closure under union; the Lean says finiteness"
                ],
                "agreed_informal": "Every regular language over Bool is finite.",
                "fix_hint": "state the union of two regular languages",
            },
        ]
    )
    rt = RoundTrip(cfg, llm, store)
    res = rt.check(
        name="regular_union",
        kind="theorem",
        lean="theorem regular_union (L : Language Bool) (h : IsRegular L) : L.Finite",
        informal="The union of two regular languages is regular.",
    )
    back_prompt = next(p for a, p in llm.prompts if a == "backtranslate")
    check(
        "back-translation prompt hides the informal statement",
        "union of two regular languages" not in back_prompt,
    )
    check(
        "back-translation prompt carries the KB definition body",
        "M.accepts = L" in back_prompt,
        back_prompt[-400:],
    )
    check("mismatch is not ok", not res.ok and res.verdict == "mismatch")
    check("report names the difference", "closure under union" in res.report())

    print("\n[2] faithful passes, imprecise passes but rewrites the English")
    llm = ScriptedVerifier(
        [
            {"reading": "For every n, n + 0 = n.", "concerns": []},
            {"verdict": "faithful", "issues": [], "agreed_informal": "n + 0 = n"},
        ]
    )
    ok = RoundTrip(cfg, llm, store).check(
        name="t",
        kind="theorem",
        lean="theorem t (n : Nat) : n + 0 = n",
        informal="Adding zero on the right changes nothing.",
    )
    check("faithful is ok", ok.ok and ok.verdict == "faithful")

    llm = ScriptedVerifier(
        [
            {"reading": "For every FINITE type, P holds.", "concerns": []},
            {
                "verdict": "imprecise",
                "issues": ["the Lean assumes [Fintype a]; the claim does not"],
                "agreed_informal": "For every finite type, P holds.",
            },
        ]
    )
    imp = RoundTrip(cfg, llm, store).check(
        name="t2", kind="theorem", lean="theorem t2 : True", informal="P holds always."
    )
    check("imprecise still passes the gate", imp.ok)
    check(
        "imprecise carries the corrected English",
        imp.agreed_informal.startswith("For every finite"),
    )

    print("\n[3] vacuity outranks agreement")
    llm = ScriptedVerifier(
        [
            {"reading": "The conclusion is True.", "concerns": ["conclusion is True"]},
            {
                "verdict": "faithful",
                "issues": [],
                "vacuous": True,
                "agreed_informal": "True",
            },
        ]
    )
    vac = RoundTrip(cfg, llm, store).check(
        name="t3", kind="theorem", lean="theorem t3 : True", informal="Something deep."
    )
    check("vacuous is rejected even when the two texts agree", not vac.ok)

    print("\n[4] a check that cannot run is flagged, not treated as a rejection")

    class Boom(ScriptedVerifier):
        def call(self, **kw):
            raise RuntimeError("no api key")

    err = RoundTrip(cfg, Boom([]), store).check(
        name="t4", kind="theorem", lean="theorem t4 : True", informal="x"
    )
    check("error verdict", err.verdict == "error" and not err.ok)

    print("\n[5] an empty informal statement cannot be compared")
    never = ScriptedVerifier([])
    none = RoundTrip(cfg, never, store).check(
        name="t5", kind="theorem", lean="theorem t5 : True", informal="  "
    )
    check(
        "missing English short-circuits",
        none.verdict == "mismatch" and not never.prompts,
    )

    print("\n[6] the paper corpus")
    corpus = Corpus(cfg.papers_dir)
    check("empty corpus reports itself", corpus.is_empty())
    check(
        "empty index tells the agent what to do instead",
        "reference list" in corpus.index(),
    )
    corpus.add_text(
        "Theorem 3.1. Every regular language satisfies the pumping lemma.\n"
        "The constant p depends only on the automaton.",
        slug="Sipser ch.1",
        subdir="tcs",
        title="Sipser, ch. 1",
        source="Sipser 3rd ed.",
        topics="automata",
    )
    papers = corpus.papers()
    check(
        "one paper indexed", len(papers) == 1 and papers[0].path == "tcs/sipser-ch-1.md"
    )
    check(
        "header parsed",
        papers[0].source == "Sipser 3rd ed." and papers[0].topics == ("automata",),
    )
    check("topic filter matches", len(corpus.papers("automata")) == 1)
    check("topic filter excludes", corpus.papers("cryptography") == [])
    hits = corpus.search(r"pumping\s+lemma")
    check("search finds the theorem", "Theorem 3.1" in hits, hits)
    check("search is case-insensitive", "Theorem 3.1" in corpus.search("PUMPING"))
    body = corpus.read("tcs/sipser-ch-1.md")
    check("read numbers its lines", "    1| ---" in body, body)
    check(
        "read reports the file length",
        "of 9)" in body.splitlines()[0],
        body.splitlines()[0],
    )
    check("read refuses escapes", "Refused" in corpus.read("../../etc/passwd"))
    check("read reports a missing file", "No such paper" in corpus.read("tcs/nope.md"))

    print("\n[7] corpus helpers")
    check("slugify", _slugify("Cook 1971: NP!") == "cook-1971-np")
    check("header parse", _parse_header("---\na: b\n---\nx")["a"] == "b")
    check("no header", _parse_header("hello") == {})
    check(
        "detag drops scripts and unescapes",
        _detag("<p>a &amp; b</p><script>junk()</script>") == "a & b",
        _detag("<p>a &amp; b</p><script>junk()</script>"),
    )

    print("\n[8] the gate as the Proposer uses it")

    class FakeKB:
        """Accepts anything Lean-shaped; the gate is what is under test here."""

        def __init__(self):
            self.added: list[dict] = []
            self.memory = Memory(cfg, store)

        def add_declaration(self, **kw):
            self.added.append(kw)
            node = types.SimpleNamespace(
                id=f"n{len(self.added)}", name=kw["name"], status="stated"
            )
            return types.SimpleNamespace(ok=True, node=node, reason="")

    def make_proposer(answers):
        llm = ScriptedVerifier(answers)
        kb = FakeKB()
        p = Proposer(
            cfg,
            cfg.proposer,
            llm,
            store,
            kb,
            None,
            corpus=Corpus(cfg.papers_dir),
            roundtrip=RoundTrip(cfg, llm, store),
        )
        p._topic = "computability"
        p._rounds = {}
        return p, kb

    item = {
        "name": "foo_thm",
        "kind": "theorem",
        "informal": "Every foo is a bar.",
        "source": "Sipser, Thm 1.1",
        "statement": "theorem foo_thm : True",
        "difficulty": "easy",
        "interest": 3,
    }
    mismatch = [
        {"reading": "True holds.", "concerns": []},
        {
            "verdict": "mismatch",
            "issues": ["the conclusion is `True`, not a claim about foos"],
            "agreed_informal": "True holds.",
            "fix_hint": "state the actual implication",
        },
    ]
    prop, kb = make_proposer(mismatch * cfg.roundtrip_max_rounds)
    out = None
    for _ in range(cfg.roundtrip_max_rounds):
        out = prop._submit({"statements": [dict(item)]})
    check("a mismatch is not inserted", kb.added == [])
    check(
        "the blind reading comes back to the agent",
        "read back" in out.content.lower() or "True holds" in out.content,
    )
    check("the agent is told how many rounds are left", "round" in out.content)
    check(
        "submit does not end the agent loop while everything is rejected", not out.done
    )
    refused = kb.memory.search_attempts("foo_thm", kinds=("roundtrip",))
    check("every refused round is in memory", len(refused) == cfg.roundtrip_max_rounds,
          str(len(refused)))
    check("the last round is marked", refused[0]["meta"].get("last_round") is True
          and refused[-1]["meta"].get("last_round") is False)
    check("it is found by topic", len(kb.memory.search_attempts(
        topic="computability", kinds=("roundtrip",))) == cfg.roundtrip_max_rounds)
    check("the record shows what the Lean says",
          "True holds" in Memory.attempt_line(refused[0])
          and "not a claim about foos" in Memory.attempt_line(refused[0]),
          Memory.attempt_line(refused[0]))

    # One more submission: the budget is spent, so it is dropped without a call.
    spent = prop._submit({"statements": [dict(item)]})
    check("the budget is enforced", "Do not" in spent.content and kb.added == [])
    check(
        "a dropped statement costs no further model calls",
        not prop.roundtrip.llm.answers,
    )

    prop2, kb2 = make_proposer(
        [
            {"reading": "For every finite type, True holds.", "concerns": []},
            {
                "verdict": "imprecise",
                "issues": ["the Lean restricts to finite types"],
                "agreed_informal": "For every finite type, True holds.",
            },
        ]
    )
    ok_out = prop2._submit({"statements": [dict(item)]})
    check("an imprecise statement is inserted", len(kb2.added) == 1)
    check(
        "the stored English is the verified reading, not the claim",
        kb2.added[0]["informal"] == "For every finite type, True holds.",
        kb2.added[0]["informal"],
    )
    check(
        "the original claim is kept for provenance",
        kb2.added[0]["meta"]["proposer_informal"] == "Every foo is a bar.",
    )
    check("the citation is stored", kb2.added[0]["meta"]["source"] == "Sipser, Thm 1.1")
    check(
        "the verdict is stored for triage",
        kb2.added[0]["meta"]["roundtrip"]["verdict"] == "imprecise",
    )
    check("an accepted batch ends the agent loop", ok_out.done)

    print("\n[9] the gate can be switched off")
    off = Config()
    off.db_path = cfg.db_path
    off.papers_dir = cfg.papers_dir
    off.roundtrip = False
    never2 = ScriptedVerifier([])
    kb3 = FakeKB()
    p3 = Proposer(off, off.proposer, never2, store, kb3, None, roundtrip=None)
    p3._topic = "computability"
    p3._submit({"statements": [dict(item)]})
    check("with the gate off nothing is checked", kb3.added and not never2.prompts)

    print("\n[10] the forward direction: English -> Lean")
    fwd_cfg = Config()
    fwd_cfg.db_path = cfg.db_path
    fwd_cfg.papers_dir = cfg.papers_dir
    fwd_cfg.roundtrip_forward = True
    fwd_cfg.roundtrip_lean_probe = False  # no Lean env in this test

    BACK_OK = [
        {"reading": "For every n, n + 0 = n.", "concerns": []},
        {"verdict": "faithful", "issues": [], "agreed_informal": "n + 0 = n"},
    ]

    llm = ScriptedVerifier(
        BACK_OK
        + [
            {"statement": "theorem t_rt (n : Nat) : n + 0 = n", "ambiguities": []},
            {"verdict": "equivalent", "issues": []},
        ]
    )
    both = RoundTrip(fwd_cfg, llm, store).check(
        name="t",
        kind="theorem",
        lean="theorem t (n : Nat) : n + 0 = n",
        informal="Adding zero on the right changes nothing.",
    )
    agents = [a for a, _ in llm.prompts]
    check(
        "all four steps run",
        agents == ["backtranslate", "judge", "formalize", "lean_judge"],
        str(agents),
    )
    fwd_prompt = next(p for a, p in llm.prompts if a == "formalize")
    check(
        "the formalizer never sees the Lean under check",
        "theorem t (n : Nat)" not in fwd_prompt,
    )
    check("the formalizer is given the English", "Adding zero" in fwd_prompt)
    check(
        "both directions agreeing passes", both.ok and both.lean_verdict == "equivalent"
    )

    print("\n  a caption the Lean matches but that does not determine it")
    llm = ScriptedVerifier(
        BACK_OK
        + [
            {
                "statement": "theorem t_rt (a b : Nat) : a + b = b + a",
                "ambiguities": ["which operation, and whether one side is zero"],
            },
            {
                "verdict": "different",
                "issues": ["A fixes the right summand to 0; B is full commutativity"],
                "english_ambiguous": True,
                "fix_hint": "say which side the zero is on",
            },
        ]
    )
    loose = RoundTrip(fwd_cfg, llm, store).check(
        name="t",
        kind="theorem",
        lean="theorem t (n : Nat) : n + 0 = n",
        informal="Addition behaves as expected.",
    )
    check("the backward direction was happy", loose.nl_ok)
    check("the forward direction is not", not loose.lean_ok and not loose.ok)
    check("the ambiguity is attributed to the English", loose.english_ambiguous)
    check(
        "the report shows both directions",
        "[Lean -> English]" in loose.report() and "[English -> Lean]" in loose.report(),
    )
    check(
        "the report carries the rival formalization", "a + b = b + a" in loose.report()
    )
    check(
        "the report lists what the English left open",
        "which operation" in loose.report(),
    )

    print("\n  an unknown forward verdict must not reject anything")
    llm = ScriptedVerifier(
        BACK_OK
        + [
            {"statement": "theorem t_rt (n : Nat) : 0 + n = n", "ambiguities": []},
            {"verdict": "equivalent", "issues": []},
        ]
    )
    r = RoundTrip(fwd_cfg, llm, store).check(
        name="t", kind="theorem", lean="theorem t (n : Nat) : n + 0 = n", informal="x"
    )
    check("equivalent passes", r.ok)

    class HalfBroken(ScriptedVerifier):
        """Answers the backward pass, then dies on the forward one."""

        def call(self, **kw):
            if kw.get("agent") in ("formalize", "lean_judge"):
                raise RuntimeError("upstream 500")
            return super().call(**kw)

    half = RoundTrip(fwd_cfg, HalfBroken(BACK_OK), store).check(
        name="t", kind="theorem", lean="theorem t (n : Nat) : n + 0 = n", informal="x"
    )
    check(
        "a broken forward pass does not reject",
        half.ok and half.lean_verdict == "unknown",
    )
    check("and says so", "could not run" in half.lean_probe)

    print("\n  a mismatch in one direction is enough")
    llm = ScriptedVerifier(
        [
            {"reading": "True holds.", "concerns": []},
            {"verdict": "mismatch", "issues": ["unrelated"], "agreed_informal": "True"},
            {"statement": "theorem t_rt : False", "ambiguities": []},
            {"verdict": "different", "issues": ["nothing in common"]},
        ]
    )
    bad = RoundTrip(fwd_cfg, llm, store).check(
        name="t", kind="theorem", lean="theorem t : True", informal="Something deep."
    )
    check(
        "both directions still run, so the report is complete",
        bad.formalization == "theorem t_rt : False",
    )
    check("rejected", not bad.ok)

    print("\n  a definition is formalized in full, body and all")
    llm = ScriptedVerifier(
        [
            {"reading": "s is a pure Nash equilibrium.", "concerns": []},
            {"verdict": "faithful", "issues": [], "agreed_informal": "equilibrium"},
            {
                "statement": "def is_pure_nash_rt (s : S) : Prop := \u2200 i, P i s",
                "ambiguities": [],
            },
            {"verdict": "equivalent", "issues": []},
        ]
    )
    rt_def = RoundTrip(fwd_cfg, llm, store)
    defn = rt_def.check(
        name="is_pure_nash",
        kind="def",
        lean="def is_pure_nash (s : S) : Prop := \u2200 i, P i s",
        informal="No player can gain by deviating alone.",
    )
    fwd_prompt = next(p for a, p in llm.prompts if a == "formalize")
    # Asking a definition for "the signature only" produced a bodiless answer,
    # and the judge then rejected the definition for having no body -- every
    # definition, on a ground the instructions had created.
    check(
        "the formalizer is asked for the body of a definition",
        "body included" in fwd_prompt,
        fwd_prompt[-300:],
    )
    check("signature-only is not demanded of it", "signature only" not in fwd_prompt)
    judge_prompt = next(p for a, p in llm.prompts if a == "lean_judge")
    check(
        "the judge is asked about definitions", "define the same notion" in judge_prompt
    )
    check("a definition can pass the forward direction", defn.ok)

    print("\n  the theorem instruction is unchanged")
    llm = ScriptedVerifier(
        BACK_OK
        + [
            {"statement": "theorem t_rt (n : Nat) : n + 0 = n", "ambiguities": []},
            {"verdict": "equivalent", "issues": []},
        ]
    )
    RoundTrip(fwd_cfg, llm, store).check(
        name="t",
        kind="theorem",
        lean="theorem t (n : Nat) : n + 0 = n",
        informal="Adding zero on the right changes nothing.",
    )
    thm_prompt = next(p for a, p in llm.prompts if a == "formalize")
    check("a theorem is still asked for its signature", "signature only" in thm_prompt)
    check("and not for a body", "body included" not in thm_prompt)

    print("\n[11] the Lean probe short-circuits the model")
    probe_cfg = Config()
    probe_cfg.db_path = cfg.db_path
    probe_cfg.papers_dir = cfg.papers_dir
    probe_cfg.roundtrip_forward = True

    class FakeEnv:
        """Says every derivation goes through -- i.e. the two forms are equivalent."""

        def __init__(self, ok=True):
            self.ok = ok
            self.sources: list[str] = []

        def elaborate(self, src, **kw):
            self.sources.append(src)
            self.kwargs = kw
            return types.SimpleNamespace(ok=self.ok)

    env = FakeEnv()
    llm = ScriptedVerifier(
        BACK_OK
        + [{"statement": "theorem t_rt (n : Nat) : n + 0 = n", "ambiguities": []}]
    )
    proved = RoundTrip(probe_cfg, llm, store, env=env).check(
        name="t", kind="theorem", lean="theorem t (n : Nat) : n + 0 = n", informal="x"
    )
    check("Lean's verdict is taken as final", proved.lean_verdict == "equivalent")
    check(
        "so the Lean judge is never called",
        "lean_judge" not in [a for a, _ in llm.prompts],
    )
    check("the defeq tier settles it in two elaborations", len(env.sources) == 2)
    check(
        "the probe assumes one side and derives the other",
        ":= sorry" in env.sources[0] and "have h := @rtAssumeDefA" in env.sources[0],
        env.sources[0],
    )
    check(
        "the two declarations are renamed apart",
        "theorem rtAssumeDefA" in env.sources[0]
        and "theorem rtGoalDefA" in env.sources[0],
        env.sources[0],
    )
    check(
        "the defeq tier does not search",
        "aesop" not in env.sources[0] and "exact h" in env.sources[0],
        env.sources[0],
    )
    check(
        "probe elaborations run on a short leash",
        env.kwargs.get("timeout") == min(probe_cfg.check_timeout, probe_cfg.roundtrip_probe_timeout),
        str(env.kwargs),
    )
    check(
        "a probe is bounded by heartbeats, which leave the REPL running",
        all(s.startswith(f"set_option maxHeartbeats {probe_cfg.roundtrip_probe_heartbeats}\n")
            for s in env.sources),
        env.sources[0],
    )

    print("\n  a search tactic that also proves the goal unaided proves nothing")

    class PickyEnv:
        """Fails `exact h`, succeeds at everything the search tier tries.

        That is the shape of `∃ m : ℕ, n ≤ m` versus `∃ m : ℕ, n < m`: not the
        same proposition, but `aesop` closes both, so the control has to catch it.
        """

        def __init__(self):
            self.sources: list[str] = []

        def elaborate(self, src, **kw):
            self.sources.append(src)
            return types.SimpleNamespace(ok="exact h" not in src)

    picky = PickyEnv()
    llm = ScriptedVerifier(
        BACK_OK
        + [
            {
                "statement": "theorem t_rt (n : Nat) : ∃ m : Nat, n < m",
                "ambiguities": [],
            },
            {"verdict": "different", "issues": ["≤ versus <"]},
        ]
    )
    tricked = RoundTrip(probe_cfg, llm, store, env=picky).check(
        name="t",
        kind="theorem",
        lean="theorem t (n : Nat) : ∃ m : Nat, n ≤ m",
        informal="x",
    )
    check(
        "the control stops a vacuous derivation being read as equivalence",
        tricked.lean_verdict == "different",
        tricked.lean_verdict,
    )
    check(
        "and the probe says why",
        "prove nothing" in tricked.lean_probe,
        tricked.lean_probe,
    )
    check(
        "the control withholds the assumption",
        any("have h := trivial" in x for x in picky.sources),
    )

    env2 = FakeEnv(ok=False)
    llm = ScriptedVerifier(
        BACK_OK
        + [
            {"statement": "theorem t_rt (n : Nat) : n + 0 = n", "ambiguities": []},
            {"verdict": "equivalent", "issues": []},
        ]
    )
    unsettled = RoundTrip(probe_cfg, llm, store, env=env2).check(
        name="t", kind="theorem", lean="theorem t (n : Nat) : n + 0 = n", informal="x"
    )
    check(
        "a probe that settles nothing falls through to the judge",
        unsettled.lean_verdict == "equivalent",
    )
    check(
        "and says the probe was inconclusive",
        "no tactic settled it" in unsettled.lean_probe,
    )

    print("\n[12] concepts: do not reinvent, but inventing is allowed")

    def submit_one(**over):
        base = {
            "name": "v_thm",
            "kind": "theorem",
            "informal": "x",
            "source": "Sipser",
            "provenance": "literature",
            "statement": "theorem v_thm : True",
            "difficulty": "easy",
            "interest": 1,
        }
        base.update(over)
        return base

    def fresh_proposer(searched=("mathlib_find_decl", "kb_search")):
        llm = ScriptedVerifier([])
        p = Proposer(
            cfg,
            cfg.proposer,
            llm,
            store,
            FakeKB(),
            None,
            corpus=Corpus(cfg.papers_dir),
            roundtrip=RoundTrip(cfg, llm, store),
        )
        p._topic = "computability"
        p._rounds = {}
        p.tool_calls = [(name, {}) for name in searched]
        return p, llm

    p0, _ = fresh_proposer()
    check(
        "an originated theorem needs no search",
        not p0._vocabulary_refusal(
            submit_one(provenance="original", rationale="generalises re_pred_or")
        ),
    )
    check(
        "a cited definition is accepted on its citation",
        not p0._vocabulary_refusal(
            submit_one(
                kind="def", provenance="literature", source="Arora & Barak, ch. 2"
            )
        ),
    )
    why = p0._vocabulary_refusal(
        submit_one(kind="def", provenance="literature", source="")
    )
    check("a `literature` definition with no citation is refused", bool(why), why)

    print("\n  a genuinely new concept is allowed, once the search is on record")
    check(
        "an originated definition passes when it searched and recorded prior art",
        not p0._vocabulary_refusal(
            submit_one(
                kind="def",
                provenance="original",
                prior_art="mathlib_find_decl 'Sensitivity' and kb_search 'sensitivity' "
                "find only Mathlib's Sensitivity conjecture file, not the measure",
            )
        ),
    )
    why = p0._vocabulary_refusal(submit_one(kind="def", provenance="original"))
    check("but not without `prior_art`", "no `prior_art`" in why, why)
    check("and the refusal explains the risk", "cut off from every lemma" in why)

    print("\n  the search has to have actually happened")
    for searched, label in (
        ((), "nothing"),
        (("kb_search",), "only the knowledge base"),
        (("mathlib_grep",), "only Mathlib"),
    ):
        p1, _ = fresh_proposer(searched)
        why = p1._vocabulary_refusal(
            submit_one(
                kind="def", provenance="original", prior_art="I thought about it"
            )
        )
        check(f"refused when the call searched {label}", "not searched" in why, why)
    p2, _ = fresh_proposer(("mathlib_grep", "kb_show"))
    check(
        "either Mathlib tool and either kb tool satisfy it",
        not p2._vocabulary_refusal(
            submit_one(
                kind="def", provenance="original", prior_art="searched, found nothing"
            )
        ),
    )

    print("\n  a definition must say which of the two grounds it stands on")
    why = p0._vocabulary_refusal(submit_one(kind="def", provenance="lemma"))
    check("`lemma` is neither ground", "must be" in why and "'lemma'" in why, why)
    for kind in ("def", "abbrev", "structure", "class", "inductive", "instance"):
        why = p0._vocabulary_refusal(submit_one(kind=kind, provenance=""))
        check(f"an unstated provenance on `{kind}` is refused", bool(why))

    print("\n  enforced in submit, before any model call")
    p3, llm3 = fresh_proposer(searched=())
    out = p3._submit(
        {
            "statements": [
                submit_one(
                    name="MyNotion",
                    kind="def",
                    provenance="original",
                    statement="def MyNotion : Prop",
                    body=":= True",
                )
            ]
        }
    )
    check("refused", p3.kb.added == [] and not out.done)
    check("and cost nothing", not llm3.prompts)

    print("\n  provenance, rationale and prior art reach the store")
    prop5, kb5 = make_proposer(
        [
            {"reading": "True holds.", "concerns": []},
            {"verdict": "faithful", "issues": [], "agreed_informal": "True holds."},
        ]
    )
    prop5.tool_calls = [("mathlib_find_decl", {}), ("kb_search", {})]
    prop5._submit(
        {
            "statements": [
                submit_one(
                    provenance="original",
                    rationale="generalises re_pred_or to countable families",
                    prior_art="searched Mathlib for countable unions of RE predicates",
                )
            ]
        }
    )
    check("stored", len(kb5.added) == 1)
    check("provenance recorded", kb5.added[0]["meta"]["provenance"] == "original")
    check(
        "rationale recorded for the Manager to judge",
        kb5.added[0]["meta"]["rationale"].startswith("generalises"),
    )
    check(
        "prior art recorded, so the Manager can redo the search",
        kb5.added[0]["meta"]["prior_art"].startswith("searched Mathlib"),
    )

    print("\n[13] a name has to be worth what it promises")

    over = name_overreach(
        "p_subset_np_inter_conp",
        "theorem p_subset_np_inter_conp {α : Type*} (P NP : Language α → Prop)\n"
        "    (hP_co : ∀ L, P L ↔ CoClass P L) (hP_NP : ∀ L, P L → NP L) :\n"
        "    ∀ L, P L → NP L ∧ CoClass NP L",
    )
    check("a name built on a bound variable is caught", over == ["np"], str(over))
    check(
        "one-letter words are too generic to be a claim",
        "p" not in over,
        str(over),
    )
    check(
        "a quantifier in the conclusion binds too",
        name_overreach("np_foo", "theorem np_foo : ∀ NP : Nat → Prop, True") == ["np"],
    )

    honest = [
        (
            "co_class_monotone",
            "theorem co_class_monotone {α : Type*} (C₁ C₂ : Language α → Prop)\n"
            "    (h : ∀ L, C₁ L → C₂ L) (L : Language α) (hL : CoClass C₁ L) : CoClass C₂ L",
        ),
        (
            "konig_matching_vertex_cover",
            "theorem konig_matching_vertex_cover {V : Type*} [Finite V] (G : SimpleGraph V)\n"
            "    (hG : G.IsBipartite) : graph_matching_num G = G.vertexCoverNum",
        ),
        (
            "list_length_append",
            "theorem list_length_append (a b : List Bool) :\n"
            "    (a ++ b).length = a.length + b.length",
        ),
        (
            "is_regular_one",
            "theorem is_regular_one {α : Type*} : (1 : Language α).IsRegular",
        ),
        ("nat_add_zero", "theorem nat_add_zero (n : Nat) : n + 0 = n"),
    ]
    for nm, st in honest:
        check(
            f"`{nm}` is not flagged",
            name_overreach(nm, st) == [],
            str(name_overreach(nm, st)),
        )

    check(
        "binders are read from the signature, not the conclusion's ascriptions",
        "rt" not in binder_names("theorem foo (n : Nat) : (n : ℝ) = (rt : ℝ)"),
        str(binder_names("theorem foo (n : Nat) : (n : ℝ) = (rt : ℝ)")),
    )
    check(
        "instance binders carry no name to shadow",
        binder_names("theorem foo {V : Type*} [Finite V] (G : SimpleGraph V) : True")
        == {"v", "g"},
        str(
            binder_names(
                "theorem foo {V : Type*} [Finite V] (G : SimpleGraph V) : True"
            )
        ),
    )

    print("\n  refused in submit, before any model call")
    p6, llm6 = fresh_proposer()
    out = p6._submit(
        {
            "statements": [
                submit_one(
                    name="np_eq_conp_iff_subset",
                    provenance="original",
                    rationale="r",
                    statement="theorem np_eq_conp_iff_subset (NP : Nat → Prop) : True",
                )
            ]
        }
    )
    check("refused", p6.kb.added == [] and not out.done)
    check("and cost nothing", not llm6.prompts)
    check(
        "the message says what to rename it to",
        "schematic form" in out.content,
        out.content[:200],
    )

    print("\n[14] renaming a node re-verifies it")

    class FakeLean:
        """Stands in for the REPL: records what was asked, answers as told."""

        def __init__(self, verified=True, ok=True, free=True):
            self.verified, self.ok, self.free = verified, ok, free
            self.elaborated: list[str] = []
            self.written: list[str] = []
            self.removed: list[str] = []
            self.roots: list[list[str]] = []

        def elaborate(self, src, **kw):
            self.elaborated.append(src)
            return CheckResult(ok=self.ok, verified=self.verified)

        def name_is_free(self, name):
            return self.free

        def write_node_file(self, node, deps):
            self.written.append(node.name)

        def remove_node_file(self, name):
            self.removed.append(name)

        def regenerate_root(self, names):
            self.roots.append(list(names))

        def node_module(self, name):
            return f"AFTD.Kb.{name}"

        def lake_build_batched(self, target, timeout=None):
            return self.lake_build([target], timeout)

        def lake_build(self, targets, timeout=None):
            return True, "Build completed successfully."

    def kb_with(env, prefix):
        st = Store(tmp / f"{prefix}.sqlite3")
        st.upsert_topic("t", domain="tcs", title="T", description="", target=5)
        return KnowledgeBase(cfg, st, env), st

    env0 = FakeLean()
    kb0, st0 = kb_with(env0, "rn")
    n0 = st0.add_node(
        name="np_thm",
        kind="theorem",
        topic="t",
        status="proved",
        statement="theorem np_thm (NP : Nat → Prop) : True",
        proof=":= trivial",
        informal="old wording",
    )

    check("a rename with no new name is refused", not kb0.rename(n0, "  ").ok)
    check("renaming to the same name is refused", not kb0.rename(n0, "np_thm").ok)
    res = kb0.rename(n0, "class_thm", reason="overreach")
    check("a straightforward rename succeeds", res.ok, res.reason)
    check("the store has the new name", st0.by_name("class_thm") is not None)
    check("and no longer the old one", st0.by_name("np_thm") is None)
    check(
        "the Lean declaration was renamed too",
        res.node.statement.startswith("theorem class_thm"),
        res.node.statement,
    )
    check("it was re-verified before committing", env0.elaborated)
    check("the old module file was removed", "np_thm" in env0.removed)
    check("the new module was written", "class_thm" in env0.written)
    check(
        "the old name stays findable",
        res.node.meta["renamed_from"][0]["name"] == "np_thm",
    )
    check(
        "the reason is kept", res.node.meta["renamed_from"][0]["reason"] == "overreach"
    )

    print("\n  refusals that protect the graph")
    env1 = FakeLean()
    kb1, st1 = kb_with(env1, "rn2")
    a = st1.add_node(
        name="lemma_a",
        kind="theorem",
        topic="t",
        status="proved",
        statement="theorem lemma_a : True",
        proof=":= trivial",
    )
    b = st1.add_node(
        name="thm_b",
        kind="theorem",
        topic="t",
        status="proved",
        statement="theorem thm_b : True",
        proof=":= by exact lemma_a",
    )
    st1.add_edge(a.id, b.id)
    r = kb1.rename(a, "lemma_a2", reason="x")
    check(
        "a node others depend on is refused",
        not r.ok and "used by" in r.reason,
        r.reason,
    )
    check("and nothing was touched", not env1.removed and st1.by_name("lemma_a"))

    taken = kb1.rename(b, "lemma_a", reason="x")
    check(
        "an already-taken name is refused",
        not taken.ok and "already a node" in taken.reason,
    )

    env2 = FakeLean(free=False)
    kb2, st2 = kb_with(env2, "rn3")
    n2 = st2.add_node(
        name="foo_thm",
        kind="theorem",
        topic="t",
        status="proved",
        statement="theorem foo_thm : True",
        proof=":= trivial",
    )
    r = kb2.rename(n2, "Nat", reason="x")
    check("a name Mathlib already uses is refused", not r.ok and "Mathlib" in r.reason)

    env3 = FakeLean()
    kb3, st3 = kb_with(env3, "rn4")
    n3 = st3.add_node(
        name="ok_thm",
        kind="theorem",
        topic="t",
        status="proved",
        statement="theorem ok_thm (NP : Nat → Prop) : True",
        proof=":= trivial",
    )
    r = kb3.rename(n3, "np_other", reason="x")
    check(
        "a replacement name that still overreaches is refused",
        not r.ok and "still names" in r.reason,
        r.reason,
    )
    r = kb3.rename(
        n3, "good_thm", statement="theorem different_name : True", reason="x"
    )
    check(
        "a statement declaring a different name is refused",
        not r.ok and "not 'good_thm'" in r.reason,
        r.reason,
    )

    env4 = FakeLean(verified=False)
    kb4, st4 = kb_with(env4, "rn5")
    n4 = st4.add_node(
        name="bad_thm",
        kind="theorem",
        topic="t",
        status="proved",
        statement="theorem bad_thm : True",
        proof=":= trivial",
    )
    r = kb4.rename(n4, "fine_thm", reason="x")
    check(
        "a rename Lean will not verify is refused",
        not r.ok and "axiom-clean" in r.reason,
        r.reason,
    )
    check("and the store is untouched", st4.by_name("bad_thm") is not None)

    print("\n[15] dependency edges come from the proof text")
    env5 = FakeLean()
    kb5, st5 = kb_with(env5, "ed")
    st5.add_node(
        name="helper_lemma",
        kind="theorem",
        topic="t",
        status="proved",
        statement="theorem helper_lemma : True",
        proof=":= trivial",
    )
    st5.add_node(
        name="future_lemma",
        kind="theorem",
        topic="t",
        status="stated",
        statement="theorem future_lemma : True",
    )
    user = st5.add_node(
        name="main_thm",
        kind="theorem",
        topic="t",
        status="proved",
        statement="theorem main_thm : True",
        proof=":= by exact helper_lemma",
    )
    added = kb5._record_used_nodes(user, user.source())
    check(
        "an edge is recorded for a lemma the proof names",
        added == ["helper_lemma"],
        str(added),
    )
    check(
        "the edge is in the graph",
        [d.name for d in st5.direct_deps(user.id)] == ["helper_lemma"],
    )
    check(
        "running again adds nothing", kb5._record_used_nodes(user, user.source()) == []
    )

    solo = st5.add_node(
        name="self_thm",
        kind="theorem",
        topic="t",
        status="proved",
        statement="theorem self_thm : True",
        proof=":= by exact self_thm",
    )
    check(
        "a node is not made to depend on itself",
        kb5._record_used_nodes(solo, solo.source()) == [],
    )
    ref_unproved = st5.add_node(
        name="early_thm",
        kind="theorem",
        topic="t",
        status="proved",
        statement="theorem early_thm : True",
        proof=":= by have := future_lemma; trivial",
    )
    check(
        "only proved nodes become dependencies",
        kb5._record_used_nodes(ref_unproved, ref_unproved.source()) == [],
    )

    print("\n  the module's imports follow the recorded edges")
    fresh = st5.get(user.id)
    kb5.materialise(fresh)
    check("materialising writes the node", "main_thm" in env5.written)

    print("\n[16] a docstring that arrives already wrapped in `/-- -/`")
    env6 = FakeLean()
    kb6, st6 = kb_with(env6, "doc")
    res = kb6.add_declaration(
        name="wrapped_doc_thm",
        kind="theorem",
        topic="t",
        statement="theorem wrapped_doc_thm : True",
        doc="/-- What it says. -/",
        informal="True holds.",
    )
    check("the declaration is accepted", res.ok, res.reason)
    stored = st6.by_name("wrapped_doc_thm")
    check(
        "the delimiters are stripped from the stored text",
        stored.doc == "What it says.",
        repr(stored.doc),
    )
    # Unstripped, `source` wraps it again and escapes the inner `-/`, giving
    # `/-- /-- ... - / -/`: two comments opened, one closed. Lean nests block
    # comments, so everything after it is swallowed and the next REPL replay
    # dies on `unterminated comment` -- naming a node id, not this one.
    src = stored.source()
    check(
        "the source it generates opens one comment and closes it",
        src.count("/--") == 1 and src.count("-/") == 1,
        src,
    )

    print("\n[17] the module layout mirrors the curriculum")
    from aftd.lean import LeanEnv, module_of

    check(
        "a domain becomes a path segment",
        module_of("myhill_nerode_iff", "tcs") == "AFTD.Kb.Tcs.MyhillNerodeIff",
        module_of("myhill_nerode_iff", "tcs"),
    )
    check(
        "no domain keeps the flat name",
        module_of("myhill_nerode_iff") == "AFTD.Kb.MyhillNerodeIff",
    )

    lean_cfg = Config()
    lean_cfg.lean_dir = tmp / "lean"
    (lean_cfg.lean_dir / "AFTD" / "Kb").mkdir(parents=True, exist_ok=True)
    domains = {"nash": "game_theory_economics", "pumping": "tcs"}
    env7 = LeanEnv(lean_cfg, domain_of=lambda n: domains.get(n, ""))
    check(
        "the file goes into its domain's directory",
        env7.node_path("nash").parent.name == "GameTheoryEconomics",
        str(env7.node_path("nash")),
    )
    root = env7.regenerate_root(["nash", "pumping"]).read_text()
    check(
        "the root imports the domain modules",
        "import AFTD.Kb.GameTheoryEconomics.Nash" in root
        and "import AFTD.Kb.Tcs.Pumping" in root,
        root,
    )
    check(
        "and groups them under a heading each",
        "-- game_theory_economics" in root and "-- tcs" in root,
        root,
    )
    # A rename deletes by a name the store can no longer place in a domain.
    d = lean_cfg.lean_dir / "AFTD" / "Kb" / "GameTheoryEconomics"
    d.mkdir(parents=True, exist_ok=True)
    (d / "Gone.lean").write_text("-- x")
    env7.remove_node_file("gone")
    check("removal sweeps the domain directories", not (d / "Gone.lean").exists())

    print(f"\n{'ALL PASSED' if not FAILS else str(FAILS) + ' FAILED'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
