"""A stale proof attempt must not replace another worker's accepted proof."""

from types import SimpleNamespace

import pytest

from aftd.config import Config
from aftd.kb import KnowledgeBase, Store
from aftd.lean import CheckResult


@pytest.mark.parametrize("stage", ["verification", "dependencies"])
def test_keep_proof_accepted_during_check(tmp_path, stage):
    store = Store(tmp_path / "kb.sqlite3")
    node = store.add_node(
        name="concurrent_goal", kind="theorem", topic="t",
        statement="theorem concurrent_goal : True", status="proving",
    )
    module = tmp_path / "ConcurrentGoal.lean"
    accepted = ":= True.intro"
    metadata = {"accepted_by": "other worker"}
    verified = CheckResult(ok=True, verified=True)
    kb = KnowledgeBase(Config(), store, SimpleNamespace(root=tmp_path))
    kb.defer_offline()

    def other_worker_finishes():
        store.update(node.id, status="proved", proof=accepted, meta=metadata,
                     axioms="propext", last_error="")
        module.write_text(node.statement + " " + accepted + "\n")

    def verify(*args):
        if stage == "verification":
            other_worker_finishes()
        return verified

    def dependencies(*args):
        if stage == "dependencies":
            other_worker_finishes()
        return []

    def unexpected_gate(*args):
        pytest.fail("a concurrently accepted proof must not be queued or rewritten")

    kb.verify_proof = verify
    kb._record_used_nodes = dependencies
    kb._gate = unexpected_gate
    assert kb.accept_proof(node, "by trivial")
    assert kb.last_proof_retained
    assert not kb.queued(node.id)
    current = store.get(node.id)
    assert current.status == "proved"
    assert current.proof == accepted
    assert current.meta == metadata
    assert current.axioms == "propext"
    assert kb.abandon_offline("stopped") == []
    assert module.read_text() == node.statement + " " + accepted + "\n"
    assert store.get(node.id).status == "proved"
    store.close()


def test_concurrent_success_does_not_validate_an_unverified_candidate(tmp_path):
    store = Store(tmp_path / "kb.sqlite3")
    node = store.add_node(
        name="unverified_candidate", kind="theorem", topic="t",
        statement="theorem unverified_candidate : True", status="proving",
    )
    kb = KnowledgeBase(Config(), store, SimpleNamespace(root=tmp_path))

    def verify(*args):
        store.update(node.id, status="proved", proof=":= True.intro")
        return CheckResult(ok=True, verified=False)

    kb.verify_proof = verify
    assert not kb.accept_proof(node, "unverified candidate")
    assert not kb.last_proof_retained
    assert store.get(node.id).proof == ":= True.intro"
    store.close()


def test_failed_check_reports_first_failure_without_rechecking(tmp_path):
    store = Store(tmp_path / "kb.sqlite3")
    node = store.add_node(
        name="timed_out_candidate", kind="theorem", topic="t",
        statement="theorem timed_out_candidate : True", status="proving",
    )
    kb = KnowledgeBase(Config(), store, SimpleNamespace(root=tmp_path))
    kb.last_rejection = "an earlier node's offline failure"
    failure = CheckResult(ok=False, timed_out=True)
    calls = []

    def verify(*args):
        calls.append(args)
        return failure

    kb.verify_proof = verify
    assert not kb.accept_proof(node, "slow candidate")
    # This is how the CLI obtains the reason after accept_proof fails.
    reason = kb.last_rejection or kb.verify_proof(node, "slow candidate").report()
    assert reason == failure.report()
    assert len(calls) == 1
    assert store.get(node.id).status == "proving"
    assert store.get(node.id).proof == ""
    store.close()
