"""Stale prover outcomes cannot downgrade a concurrently accepted proof."""


import pytest

from aftd.agents.base import AgentRun
from aftd.config import Config
from aftd.kb import Store
from aftd.kb.inbox import Inbox
from aftd import orchestrator as orchestrator_module
from aftd.orchestrator import Orchestrator, RunState, _update_unless_proved


@pytest.mark.parametrize("result", [
    {"kind": "problem", "problem": "duplicate", "explanation": "already declared"},
    {"kind": "decompose"},
    {"kind": "escalate", "why": "failed"},
    None,
])
@pytest.mark.parametrize("when", ["during_prover", "during_recording"])
def test_concurrent_proof_wins_over_stale_outcome(tmp_path, result, when):
    store = Store(tmp_path / "kb.sqlite3")
    node = store.add_node(name="concurrent_outcome", kind="theorem", topic="t",
                          statement="theorem concurrent_outcome : True", status="proving")
    accepted = ":= True.intro"

    def accept():
        store.update(node.id, status="proved", proof=accepted, last_error="")

    class Prover:
        debrief = {}

        def prove(self, _node):
            if when == "during_prover":
                accept()
            return AgentRun(ok=result is not None, result=result, reason="no proof")

    orch = Orchestrator.__new__(Orchestrator)
    orch.cfg = Config()
    orch.store, orch.state = store, RunState()
    orch.log = lambda _message: None
    orch._prover = lambda: Prover()
    orch._record_prove_attempt = lambda *_args: accept() if when == "during_recording" else None
    orch.run_manager_decompose = lambda *_args: pytest.fail("proved node was decomposed")
    orch._hand_up_proof = lambda *_args: pytest.fail("proved node was handed up")

    assert orch.run_prover(node) == "proved"
    current = store.get(node.id)
    assert current.status == "proved"
    assert current.proof == accepted
    assert current.last_error == ""
    store.close()


def test_atomic_update_preserves_newly_proved_node(tmp_path):
    store = Store(tmp_path / "kb.sqlite3")
    node = store.add_node(name="atomic_outcome", kind="theorem", topic="t",
                          statement="theorem atomic_outcome : True", status="proving")
    store.update(node.id, status="proved", proof=":= True.intro", last_error="")
    assert not _update_unless_proved(store, node.id, status="stuck", last_error="stale")
    current = store.get(node.id)
    assert current.status == "proved"
    assert current.proof == ":= True.intro"
    assert current.last_error == ""
    store.close()


def test_atomic_update_still_records_an_unproved_failure(tmp_path):
    store = Store(tmp_path / "kb.sqlite3")
    node = store.add_node(name="unproved_outcome", kind="theorem", topic="t",
                          statement="theorem unproved_outcome : True", status="proving")
    assert _update_unless_proved(store, node.id, status="stuck", last_error="failed")
    current = store.get(node.id)
    assert current.status == "stuck"
    assert current.last_error == "failed"
    store.close()


def test_proof_arriving_just_before_failure_update_wins(tmp_path, monkeypatch):
    store = Store(tmp_path / "kb.sqlite3")
    node = store.add_node(name="last_moment", kind="theorem", topic="t",
                          statement="theorem last_moment : True", status="proving")

    class Prover:
        debrief = {}

        def prove(self, _node):
            return AgentRun(True, result={"kind": "problem", "problem": "duplicate"})

    orch = Orchestrator.__new__(Orchestrator)
    orch.cfg, orch.store, orch.state = Config(), store, RunState()
    orch.log = lambda _message: None
    orch._prover = lambda: Prover()
    orch._record_prove_attempt = lambda *_args: None
    orch.run_manager_decompose = lambda *_args: pytest.fail("proved node was decomposed")
    original = orchestrator_module._update_unless_proved

    def race(store_, node_id, **fields):
        store_.update(node_id, status="proved", proof=":= True.intro", last_error="")
        return original(store_, node_id, **fields)

    monkeypatch.setattr(orchestrator_module, "_update_unless_proved", race)
    assert orch.run_prover(node) == "proved"
    assert store.get(node.id).status == "proved"
    assert store.get(node.id).last_error == ""
    store.close()


def test_proof_arriving_during_handup_triage_is_not_queued(tmp_path):
    store = Store(tmp_path / "kb.sqlite3")
    node = store.add_node(name="triage_race", kind="theorem", topic="t",
                          statement="theorem triage_race : True", status="proving")
    orch = Orchestrator.__new__(Orchestrator)
    orch.cfg, orch.store = Config(), store
    orch.cfg.claude_code = True
    orch.log = lambda _message: None

    def triage(*_args):
        store.update(node.id, status="proved", proof=":= True.intro")
        return "worth_it", ""

    orch._triage_hand_up = triage
    assert not orch._hand_up_proof(node, "stale", tried="attempt")
    assert store.get(node.id).status == "proved"
    assert Inbox(store).pending("prove", node.name) is None
    store.close()
