"""Stored target definitions must survive agent checks and proof submission."""

import pytest

from aftd.agents.manager import Manager
from aftd.agents.prover import Prover
from aftd.agents.tools import check_statement_tool, lean_check_tool
from aftd.config import Config, ModelSpec
from aftd.kb import KnowledgeBase, Store
from aftd.lean import CheckResult, declared_names
from aftd.lean.source import prepend_helpers


STORED = "open Finset\ndef target_aux : Nat := 7"
EXTRA = "theorem target_aux_eq : target_aux = 7 := rfl"


class RecordingEnv:
    def __init__(self):
        self.calls = []
        self.written = None
        self.build_ok = True
        self.proof_ok = True

    def elaborate(self, source, **kwargs):
        self.calls.append((source, kwargs))
        return CheckResult(ok=True, verified=self.proof_ok,
                           axioms={n: ["propext"] for n in declared_names(source)})

    def name_is_free(self, name):
        return True

    def node_module(self, name):
        return f"AFTD.Kb.{name}"

    def write_node_file(self, node, deps):
        self.written = node

    def remove_node_file(self, name):
        pass

    def lake_build_batched(self, target, timeout=None):
        return self.build_ok, "offline failure"

    def regenerate_root(self, names):
        pass


@pytest.fixture
def target(tmp_path):
    store = Store(tmp_path / "kb.sqlite3")
    env = RecordingEnv()
    env.root = tmp_path  # where the accept locks live
    cfg = Config()
    kb = KnowledgeBase(cfg, store, env)
    node = store.add_node(name="target", kind="theorem", topic="t",
                          statement="theorem target : target_aux = 7",
                          status="stated", meta={"helpers": STORED})
    yield cfg, store, env, kb, node
    store.close()


def test_stored_context_is_visible_and_checked(target):
    _, _, env, kb, node = target
    assert STORED in kb.prover_context(node)
    assert kb.verify_proof(node, ":= rfl").verified
    source, options = env.calls[-1]
    assert source.startswith(STORED)
    assert set(options["check_axioms"]) == {"target_aux", "target"}


def test_anonymous_local_instance_has_same_name_at_both_gates(target):
    _, _, env, kb, node = target
    node.meta["helpers"] = "local instance : Inhabited Nat := ⟨0⟩"
    assert kb.verify_proof(node, ":= by trivial").verified
    checked = env.calls[-1][0]
    rendered = node.source()
    instance = checked.splitlines()[0]
    assert instance.startswith("local instance  aftdLocal_")
    assert instance in rendered


def test_operator_can_replace_helper_context(target):
    _, _, env, kb, node = target
    replacement = "def target_aux : Nat := 8"
    kb.verify_proof(node, ":= rfl", replacement)
    assert replacement in env.calls[-1][0]
    assert STORED not in env.calls[-1][0]


@pytest.mark.parametrize("role", ["prover", "manager"])
def test_target_tools_receive_stored_definitions(target, role):
    cfg, store, env, kb, node = target
    if role == "prover":
        agent = Prover(cfg, ModelSpec(), None, store, kb, None)
        agent.node = node
    else:
        agent = Manager(cfg, ModelSpec(), None, store, kb, None)
        agent._parent = node
    tools = {t.name: t for t in agent.tools()}
    tools["lean_check"].fn({"code": "#check target_aux"})
    assert env.calls[-1][0] == STORED + "\n\n#check target_aux"
    tools["check_statement"].fn({"statement": node.statement})
    assert env.calls[-1][0].startswith(STORED + "\n\n" + node.statement)


@pytest.mark.parametrize("copied", [False, True])
def test_submit_preserves_definitions_and_new_lemmas_at_both_gates(target, copied):
    cfg, store, env, kb, node = target
    prover = Prover(cfg, ModelSpec(), None, store, kb, None)
    prover.node = node
    helpers = STORED + "\n\n" + EXTRA if copied else EXTRA
    result = prover._submit({"proof": ":= target_aux_eq", "helper_lemmas": helpers})
    assert result.done and not result.is_error
    source, options = env.calls[0]
    assert source.count("def target_aux : Nat") == 1
    assert source.index(STORED) < source.index(EXTRA) < source.index(node.statement)
    assert set(options["check_axioms"]) == {"target_aux", "target_aux_eq", "target"}
    assert env.written.meta["helpers"] == STORED + "\n\n" + EXTRA
    assert store.get(node.id).meta["helpers"] == env.written.meta["helpers"]
    assert store.get(node.id).status == "proved"


@pytest.mark.parametrize("gate", ["axioms", "offline"])
def test_helper_context_does_not_bypass_either_gate(target, gate):
    cfg, store, env, kb, node = target
    env.proof_ok = gate != "axioms"
    env.build_ok = gate != "offline"
    prover = Prover(cfg, ModelSpec(), None, store, kb, None)
    prover.node = node
    result = prover._submit({"proof": ":= rfl"})
    assert "REJECTED" in result.content and not result.done
    assert store.get(node.id).status == "stated"
    if gate == "axioms":
        assert env.written is None


def test_check_statement_applies_existing_bans_to_stored_context(target):
    _, _, env, _, _ = target
    result = check_statement_tool(env, "axiom illicit : False").fn(
        {"name": "target", "statement": "theorem target : True"})
    assert result.is_error and "not allowed" in result.content
    assert not env.calls


def test_tools_without_a_target_keep_their_original_source(target):
    _, _, env, _, _ = target
    lean_check_tool(env).fn({"code": "#check Nat"})
    assert env.calls[-1][0] == "#check Nat"
    assert prepend_helpers(STORED, STORED) == STORED
