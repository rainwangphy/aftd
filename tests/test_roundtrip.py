"""Round-trip gate and paper corpus. No Lean and no API key needed."""

from __future__ import annotations

import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config
from aftd.literature import Corpus, _detag, _parse_header, _slugify
from aftd.agents.proposer import Proposer
from aftd.roundtrip import RoundTrip
from aftd.store import Store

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
        env.kwargs.get("timeout") == probe_cfg.roundtrip_probe_timeout,
        str(env.kwargs),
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

    print(f"\n{'ALL PASSED' if not FAILS else str(FAILS) + ' FAILED'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
