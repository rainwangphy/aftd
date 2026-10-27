"""Deep-session handoffs remain visible in a theorem's memory trail."""

import pytest

from aftd.config import Config
from aftd.kb.inbox import Inbox
from aftd.kb.memory import Memory, record_handed_up
from aftd.kb.store import Store


@pytest.fixture
def memory_store(tmp_path):
    cfg = Config(db_path=tmp_path / "kb.sqlite3")
    store = Store(cfg.db_path)
    try:
        yield cfg, store
    finally:
        store.close()


def test_deep_handoff_links_the_theorem(memory_store):
    cfg, store = memory_store
    node = store.add_node(name="deep_target", kind="theorem", topic="number_theory",
                          statement="theorem deep_target : True", status="stated")
    inbox = Inbox(store)
    item = inbox.add("deep", node.name, why="needs a structural proof")
    inbox.close(item, "returned", "the primitive-ray bridge remains open")

    mem = Memory(cfg, store)
    trail = mem.attempts(node_id=node.id, fingerprint=mem.node_fp(node))
    assert len(trail) == 2
    assert all(a["node_id"] == node.id for a in trail)
    assert "primitive-ray bridge" in trail[-1]["approach"]


@pytest.mark.parametrize("kind", ["deep", "prove"])
def test_legacy_unlinked_handoff_is_in_the_named_trail(memory_store, kind):
    cfg, store = memory_store
    for note in ("handed up", "returned: the previous session's findings"):
        record_handed_up(store, item_kind=kind, ref="legacy_target",
                         outcome="open", note=note)
    record_handed_up(store, item_kind="review_post", ref="legacy_target",
                     outcome="open", note="unrelated review")
    node = store.add_node(name="legacy_target", kind="theorem", topic="number_theory",
                          statement="theorem legacy_target : True", status="stated")

    mem = Memory(cfg, store)
    trail = mem.attempts(node_id=node.id, fingerprint=mem.node_fp(node))
    assert len(trail) == 2
    assert all(a["node_id"] is None for a in trail)
    assert len({a["id"] for a in trail}) == 2
    assert "previous session's findings" in trail[-1]["approach"]
    assert not mem.attempts(node_id=node.id, kinds=("prove",))
