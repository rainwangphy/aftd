"""One accept of a node at a time: raced accepts left the module with one proof
and the store with the other (2026-11-01..05), which ended the compiled prefix
of every fresh REPL session there."""

import fcntl
import threading
import time
from dataclasses import replace

import pytest

from aftd.config import Config
from aftd.kb.knowledge_base import KnowledgeBase
from aftd.kb.store import Store
from aftd.lean.env import CheckResult

OK = CheckResult(ok=True, verified=True)


@pytest.fixture
def kb(tmp_path, monkeypatch):
    cfg = Config()
    cfg.lean_dir = tmp_path / "lean"
    cfg.accept_lock_wait_s = 0.5
    store = Store(tmp_path / "kb.sqlite3")
    kb = KnowledgeBase.open(cfg, store)
    monkeypatch.setattr(kb, "_record_used_nodes", lambda *_a: [])
    monkeypatch.setattr(kb, "_drop_unused_lemmas", lambda *_a: None)
    monkeypatch.setattr(kb.env, "regenerate_root", lambda *_a: None)
    yield kb
    store.close()


def stated(kb, name="raced"):
    return kb.store.add_node(name=name, kind="theorem", topic="algorithms",
                             statement=f"theorem {name} : True", status="stated")


def lock_file(kb, node):
    return kb.env.root / ".lake" / "aftd-accept" / f"{node.id}.lock"


def test_a_held_lock_turns_the_second_accept_away(kb, monkeypatch):
    node = stated(kb)
    monkeypatch.setattr(kb, "_offline_gate", lambda _n: pytest.fail("built while locked"))
    lock_file(kb, node).parent.mkdir(parents=True, exist_ok=True)
    with open(lock_file(kb, node), "a") as fh:
        fcntl.flock(fh, fcntl.LOCK_EX)  # another process, mid-accept
        t0 = time.time()
        assert not kb.accept_proof(node, ":= trivial", check=OK)
        assert time.time() - t0 < 5
    assert "another worker" in kb.last_rejection
    assert kb.store.get(node.id).status == "stated"


def test_concurrent_accepts_keep_one_proof(kb, monkeypatch):
    node = stated(kb)
    written = {}
    # The module write, then `lake build`: the first accept writes first and
    # builds long, the second writes after it and builds fast -- so without
    # the lock the module ends with the second's proof and the store with
    # the first's.
    build_s = {":= trivial": 0.4, ":= True.intro": 0.05}

    def gate(n):
        written["proof"] = n.proof
        time.sleep(build_s[n.proof])
        return None

    monkeypatch.setattr(kb, "_offline_gate", gate)
    kb.cfg.accept_lock_wait_s = 5
    results = {}

    def accept(proof):
        results[proof] = kb.accept_proof(node, proof, check=OK)

    threads = []
    for p in build_s:
        threads.append(threading.Thread(target=accept, args=(p,)))
        threads[-1].start()
        time.sleep(0.1)
    for t in threads:
        t.join()
    current = kb.store.get(node.id)
    assert current.status == "proved"
    # The module on disk holds the proof the store holds: the second accept
    # waited, saw the node proved, and kept that proof without writing its own.
    assert written["proof"] == current.proof
    assert all(results.values())


def test_a_batch_holds_the_lock_until_its_flush(kb, monkeypatch):
    node = stated(kb)
    monkeypatch.setattr(kb.env, "write_node_file", lambda *_a: None)
    monkeypatch.setattr(kb, "_build_batch", lambda mods, uses=None: (set(mods), ""))
    kb.cfg.offline_gate = True
    kb.defer_offline()
    assert kb.accept_proof(node, ":= trivial", check=OK)

    def held() -> bool:
        with open(lock_file(kb, node), "a") as fh:
            try:
                fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                return True
            fcntl.flock(fh, fcntl.LOCK_UN)
            return False

    assert held()
    # This batch's own second accept of it does not wait for itself.
    t0 = time.time()
    assert not kb.accept_proof(kb.store.get(node.id), ":= True.intro", check=OK)
    assert time.time() - t0 < 0.4
    kb.flush_offline()
    assert not held()
    assert kb.store.get(node.id).status == "proved"
    assert kb.store.get(node.id).proof == ":= trivial"


def test_accept_preserves_metadata_changed_during_offline_build(kb, monkeypatch):
    node = stated(kb, "metadata_race")
    kb.store.update(node.id, meta={"provenance": "literature", "source": "old"})
    node = kb.store.get(node.id)
    module = kb.env.node_path(node.name)

    def gate(_node):
        module.parent.mkdir(parents=True, exist_ok=True)
        module.write_text("/-!\n# metadata_race\n\nTopic: algorithms\n\n"
                          "Provenance: formalization of a published result. Source: old\n\n-/\n")
        kb.store.update(node.id, meta={"provenance": "original", "source": "correct"})
        return None

    monkeypatch.setattr(kb, "_offline_gate", gate)
    assert kb.accept_proof(node, ":= trivial", helpers="private lemma aux : True := trivial",
                           check=OK)
    current = kb.store.get(node.id)
    assert current.status == "proved"
    assert current.meta == {"provenance": "original", "source": "correct",
                            "helpers": "private lemma aux : True := trivial"}
    assert "Provenance: original. Related work: correct" in module.read_text()


def test_accept_uses_metadata_corrected_before_offline_build(kb, monkeypatch):
    node = stated(kb, "metadata_before_build")
    kb.store.update(node.id, meta={"provenance": "original", "source": "correct"})

    def gate(candidate):
        assert candidate.meta["source"] == "correct"
        return None

    monkeypatch.setattr(kb, "_offline_gate", gate)
    assert kb.accept_proof(node, ":= trivial", check=OK)
    assert kb.store.get(node.id).meta["source"] == "correct"


def test_accept_keeps_import_provenance_with_concurrent_metadata(kb, monkeypatch):
    node = stated(kb, "import_metadata_race")
    node = replace(node, meta={"lean_from": {"repo": "example"}})

    def gate(_node):
        kb.store.update(node.id, meta={"source": "corrected"})
        return None

    monkeypatch.setattr(kb, "_offline_gate", gate)
    assert kb.accept_proof(node, ":= trivial", check=OK)
    assert kb.store.get(node.id).meta == {
        "source": "corrected", "lean_from": {"repo": "example"}}


def test_a_failed_batch_releases_the_lock(kb, monkeypatch):
    node = stated(kb)
    monkeypatch.setattr(kb.env, "write_node_file", lambda *_a: None)
    monkeypatch.setattr(kb, "_drop_module", lambda _name: None)
    kb.cfg.offline_gate = True
    kb.defer_offline()
    assert kb.accept_proof(node, ":= trivial", check=OK)
    kb.abandon_offline("stopping")
    with open(lock_file(kb, node), "a") as fh:
        fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)  # free again
    assert kb.store.get(node.id).status == "stated"


def test_a_node_being_accepted_is_not_retired(kb):
    """The manager retired a node while `aftd add` was building its proof: the
    module went, the add then marked the node proved, and the publish found
    `AFTD.lean` importing a module that did not exist (2026-12-09)."""
    node = stated(kb, "mid_accept")
    lock_file(kb, node).parent.mkdir(parents=True, exist_ok=True)
    with open(lock_file(kb, node), "a") as fh:
        fcntl.flock(fh, fcntl.LOCK_EX)  # another process, mid-accept
        assert not kb.reject(node, "undefined identifiers", verdict="ill_formed")
    assert kb.store.get(node.id).status == "stated"


def test_a_free_node_is_retired(kb, monkeypatch):
    monkeypatch.setattr(kb.env, "remove_node_file", lambda *_a: None)
    node = stated(kb, "free_node")
    assert kb.reject(node, "duplicate of another node", verdict="")
    assert kb.store.get(node.id).status == "rejected"


def orphan(kb, name="orphan_def"):
    """A definition whose process died before its batch was built."""
    return kb.store.add_node(name=name, kind="def", topic="algorithms",
                             statement=f"def {name} : Nat", proof=":= 1", status="proposed")


def test_a_definition_left_by_a_dead_process_is_built(kb, monkeypatch):
    node = orphan(kb)
    monkeypatch.setattr(kb, "_elaborate_candidate", lambda *_a, **_k: OK)
    monkeypatch.setattr(kb.env, "write_node_file", lambda *_a: None)
    monkeypatch.setattr(kb, "_build_batch", lambda mods, uses=None: (set(mods), ""))
    kb.cfg.offline_gate = True
    kb.defer_offline()
    assert kb.resume_definition(node) is None
    assert kb.queued(node.id) and kb.store.get(node.id).status == "proposed"
    kb.flush_offline()
    assert kb.store.get(node.id).status == "proved"
    with open(lock_file(kb, node), "a") as fh:
        fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)  # released


def test_a_definition_another_process_is_building_is_left_alone(kb, monkeypatch):
    node = orphan(kb)
    monkeypatch.setattr(kb, "_elaborate_candidate", lambda *_a, **_k: OK)
    monkeypatch.setattr(kb, "_offline_gate", lambda _n: pytest.fail("built while locked"))
    lock_file(kb, node).parent.mkdir(parents=True, exist_ok=True)
    with open(lock_file(kb, node), "a") as fh:
        fcntl.flock(fh, fcntl.LOCK_EX)
        assert "another process" in kb.resume_definition(node)
    assert kb.store.get(node.id).status == "proposed"


def test_interrupted_definition_can_be_resubmitted_but_failed_one_cannot(kb, monkeypatch):
    node = orphan(kb)
    monkeypatch.setattr(kb, "_elaborate_candidate", lambda *_a, **_k: OK)
    monkeypatch.setattr(kb.env, "write_node_file", lambda *_a: None)
    monkeypatch.setattr(kb, "_drop_module", lambda _name: None)
    kb.cfg.offline_gate = True
    kb.defer_offline()
    stopped = "the run stopped before its batch was built"
    assert kb.resume_definition(node) is None
    kb.abandon_offline(stopped)
    assert kb.store.get(node.id).status == "proposed"
    # Older interrupted runs recorded the same diagnostic as a rejection.
    kb.store.update(node.id, status="rejected", last_error=stopped)
    old = kb.store.get(node.id)
    assert kb.definition_pending(old)
    assert kb.resume_definition(old) is None
    assert kb.queued(node.id)
    kb.abandon_offline("OFFLINE BUILD REJECTED: invalid module")
    rejected = kb.store.get(node.id)
    assert rejected.status == "rejected" and not kb.definition_pending(rejected)
    assert kb.resume_definition(rejected)
    assert not kb.queued(node.id)


def test_a_resumed_definition_lean_refuses_is_not_built(kb, monkeypatch):
    node = orphan(kb)
    monkeypatch.setattr(kb, "_elaborate_candidate",
                        lambda *_a, **_k: CheckResult(ok=False, verified=False))
    monkeypatch.setattr(kb, "_offline_gate", lambda _n: pytest.fail("built unchecked"))
    assert "not axiom-clean" in kb.resume_definition(node)
    assert kb.store.get(node.id).status == "proposed"
