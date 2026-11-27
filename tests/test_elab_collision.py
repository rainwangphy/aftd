"""Elaborated-type fingerprints are lookup keys, not equality proofs."""

from aftd.config import Config
from aftd.kb.knowledge_base import KnowledgeBase
from aftd.kb.store import Store
from aftd.lean.env import CheckResult, Diagnostic, LeanEnv
from aftd.lean.source import statement_fingerprint


class CompareEnv:
    def __init__(self, results):
        self.results = results
        self.calls = []

    def same_elaborated_type(self, first, second):
        self.calls.append((first, second))
        value = self.results[second]
        if isinstance(value, Exception):
            raise value
        return value


class TruncatedEnv(CompareEnv):
    def elaborate(self, source, **kwargs):
        return CheckResult(ok=True)

    def name_is_free(self, name):
        return True

    def elaborated_type(self, statement):
        return "let large_table := ⋯; ⋯"


def make_kb(tmp_path, results):
    cfg = Config(db_path=tmp_path / "kb.sqlite3", memory_gate=True)
    store = Store(cfg.db_path)
    store.upsert_topic("t", domain="tcs", title="T", description="", target=1)
    return KnowledgeBase(cfg, store, CompareEnv(results))


def add_live(kb, name, statement, elab="same"):
    return kb.store.add_node(
        name=name, kind="theorem", topic="t", statement=statement, status="stated",
        meta={"fingerprint": statement_fingerprint("theorem", statement),
              "fingerprint_version": 2, "elab_fp": elab},
    )


def gate(kb, statement, fp=None, elab="same"):
    return kb._memory_gate("candidate", fp or statement_fingerprint("theorem", statement),
                           elab, "agents", "", "operator", {}, statement=statement)


def test_collision_checked_against_every_live_match(tmp_path):
    old1 = "theorem old1 : P 1"
    old2 = "theorem old2 : P 2"
    candidate = "theorem candidate : P 3"
    kb = make_kb(tmp_path, {old1: False, old2: True})
    try:
        add_live(kb, "old1", old1)
        add_live(kb, "old2", old2)
        refusal, retry = gate(kb, candidate)
        assert "old2" in refusal and retry is None
        assert kb.env.calls == [(candidate, old1), (candidate, old2)]
        kb.env.results[old2] = False
        assert gate(kb, candidate) == ("", None)
    finally:
        kb.store.close()


def test_add_accepts_distinct_truncated_types_but_blocks_a_real_repeat(tmp_path):
    first = "theorem first : ∀ n : Nat, n = n"
    second = "theorem second : ∃ n : Nat, n = n"
    duplicate = "theorem duplicate (n : Nat) : n = n"
    cfg = Config(db_path=tmp_path / "kb.sqlite3", memory_gate=True,
                 trivial_probe=False, reuse_probe=False)
    store = Store(cfg.db_path)
    store.upsert_topic("t", domain="tcs", title="T", description="", target=1)
    env = TruncatedEnv({first: False, second: False})
    kb = KnowledgeBase(cfg, store, env)
    try:
        assert kb.add_declaration(name="first", kind="theorem", topic="t", statement=first).ok
        assert kb.add_declaration(name="second", kind="theorem", topic="t", statement=second).ok
        env.results[first] = True
        result = kb.add_declaration(name="duplicate", kind="theorem", topic="t", statement=duplicate)
        assert not result.ok and "first" in result.reason
    finally:
        store.close()


def test_text_repeat_and_inconclusive_comparison_remain_blocked(tmp_path):
    old = "theorem old : P 1"
    candidate = "theorem candidate : P 2"
    kb = make_kb(tmp_path, {old: None})
    try:
        add_live(kb, "old", old)
        assert "old" in gate(kb, candidate)[0]
        kb.env.results[old] = RuntimeError("Lean unavailable")
        assert "old" in gate(kb, candidate)[0]
        kb.env.calls.clear()
        assert "old" in gate(kb, old)[0]
        assert not kb.env.calls
    finally:
        kb.store.close()


def test_colliding_verdicts_are_checked_without_losing_repeat_blocking(tmp_path):
    old1 = "theorem old1 : P 1"
    old2 = "theorem old2 : P 2"
    candidate = "theorem candidate : P 3"
    kb = make_kb(tmp_path, {old1: True, old2: False})
    try:
        kb.memory.record_verdict(verdict="disproved", kind="theorem", statement=old1,
                                 elab_fp="same", evidence="old one")
        kb.memory.record_verdict(verdict="disproved", kind="theorem", statement=old2,
                                 elab_fp="same", evidence="old two")
        refusal, _ = gate(kb, candidate)
        assert "disproved" in refusal or "negation" in refusal
        assert {second for _, second in kb.env.calls} == {old1, old2}
        kb.env.results[old1] = False
        assert gate(kb, candidate) == ("", None)
        kb.env.results[old1] = None
        assert gate(kb, candidate)[0]
    finally:
        kb.store.close()


def test_comparison_builds_prop_definitions_and_fails_closed():
    env = object.__new__(LeanEnv)
    commands = []

    def elaborate(command):
        commands.append(command)
        return CheckResult(ok=True, diagnostics=[Diagnostic("info", 0, 0,
                                                             "AFTD_TYPE_COMPARE_DIFFERENT")])

    env.elaborate = elaborate
    assert env.same_elaborated_type("theorem a (n : Nat) : n = n",
                                    "lemma b : ∀ n : Nat, n = n") is False
    assert commands[0].count("noncomputable def ") == 2
    assert ": Prop :=  n = n" in commands[0]
    assert ": Prop :=  ∀ n : Nat, n = n" in commands[0]
    assert "sorry" not in commands[0]
    env.elaborate = lambda command: CheckResult(ok=False)
    assert env.same_elaborated_type("theorem a : True", "theorem b : False") is None
