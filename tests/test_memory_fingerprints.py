"""Fingerprint nested type ascriptions without losing earlier memory."""

from aftd.config import Config
from aftd.kb.memory import Memory
from aftd.kb.store import Store
from aftd.lean import source


FIRST = "theorem first (h : P (fun i g => (old_values i g : ℝ))) : Q h"
SECOND = "theorem second (h : P (fun i g => (new_values i g : ℝ))) : Q h"
RENAMED = "theorem renamed (proof : P (fun x y => (old_values x y : ℝ))) : Q proof"


def test_nested_ascription_preserves_constants_and_alpha_renaming():
    assert source.statement_fingerprint("theorem", FIRST) != source.statement_fingerprint("theorem", SECOND)
    assert source.statement_fingerprint("theorem", FIRST) == source.statement_fingerprint("theorem", RENAMED)
    assert "old_values" in source.canonical_statement(FIRST)


def test_fingerprint_migration_keeps_verdicts_and_attempts(tmp_path, monkeypatch):
    cfg = Config(db_path=tmp_path / "kb.sqlite3")
    store = Store(cfg.db_path)
    try:
        memory = Memory(cfg, store)
        fixed = source.bound_names

        def legacy(statement):
            names = source._group_names(source._binder_region(statement))
            for match in source._BINDER_INTRO.finditer(statement):
                chunk = match.group(1)
                if source._GROUP.search(chunk):
                    names += source._group_names(chunk)
                else:
                    names += [w for w in chunk.split(":")[0].split()
                              if source._SIMPLE_IDENT.match(w) and w != "_"]
            return list(dict.fromkeys(names))

        monkeypatch.setattr(source, "bound_names", legacy)
        old = source.statement_fingerprint("theorem", FIRST)
        assert old == source.statement_fingerprint("theorem", SECOND)
        node = store.add_node(name="first", kind="theorem", topic="fair_division",
                              statement=FIRST, status="stated", meta={"fingerprint": old})
        retry = store.add_node(name="retry", kind="theorem", topic="fair_division",
                               statement="theorem retry : True", status="stated",
                               meta={"fingerprint": "current", "fingerprint_version": 2,
                                     "retry_of": old})
        memory.record_attempt(kind="prove", outcome="failed", node=node, approach="earlier route")
        memory.record_verdict(verdict="false_claimed", node=node, evidence="earlier evidence")
        monkeypatch.setattr(source, "bound_names", fixed)

        migrated = Memory(cfg, store)
        new = source.statement_fingerprint("theorem", FIRST)
        assert new != old
        assert migrated.node_fp(store.get(node.id)) == new
        assert migrated.live_duplicate(source.statement_fingerprint("theorem", RENAMED)).id == node.id
        assert migrated.live_duplicate(source.statement_fingerprint("theorem", SECOND)) is None
        assert migrated.get(new)["verdict"] == "false_claimed"
        assert migrated.get(new)["evidence"] == "earlier evidence"
        assert store.get(retry.id).meta["retry_of"] == new
        assert migrated.attempts(fingerprint=new)[0]["approach"] == "earlier route"
        assert migrated.check(fingerprint=new, strength="agents").allowed is False
        assert migrated.check(fingerprint=source.statement_fingerprint("theorem", SECOND),
                              strength="agents") is None
    finally:
        store.close()


def test_unaffected_definition_verdict_without_node_is_retained(tmp_path):
    cfg = Config(db_path=tmp_path / "kb.sqlite3")
    store = Store(cfg.db_path)
    try:
        memory = Memory(cfg, store)
        fingerprint = memory.record_verdict(verdict="rejected", kind="def",
                                            statement="def orphan (x : ℕ) : ℕ",
                                            body=":= x", evidence="still blocked")
        assert Memory(cfg, store).get(fingerprint)["evidence"] == "still blocked"
    finally:
        store.close()


def test_migration_separates_old_collisions_by_node(tmp_path, monkeypatch):
    cfg = Config(db_path=tmp_path / "kb.sqlite3")
    store = Store(cfg.db_path)
    try:
        memory = Memory(cfg, store)
        fixed = source.bound_names

        def legacy(statement):
            names = source._group_names(source._binder_region(statement))
            for match in source._BINDER_INTRO.finditer(statement):
                chunk = match.group(1)
                if source._GROUP.search(chunk):
                    names += source._group_names(chunk)
                else:
                    names += [w for w in chunk.split(":")[0].split()
                              if source._SIMPLE_IDENT.match(w) and w != "_"]
            return list(dict.fromkeys(names))

        monkeypatch.setattr(source, "bound_names", legacy)
        old = source.statement_fingerprint("theorem", FIRST)
        first = store.add_node(name="first", kind="theorem", topic="fair_division",
                               statement=FIRST, status="stated", meta={"fingerprint": old})
        second = store.add_node(name="second", kind="theorem", topic="fair_division",
                                statement=SECOND, status="stated", meta={"fingerprint": old})
        memory.record_attempt(kind="prove", outcome="failed", node=first, approach="first route")
        memory.record_attempt(kind="prove", outcome="failed", node=second, approach="second route")
        memory.record_verdict(verdict="false_claimed", node=first)
        monkeypatch.setattr(source, "bound_names", fixed)

        migrated = Memory(cfg, store)
        first_fp = source.statement_fingerprint("theorem", FIRST)
        second_fp = source.statement_fingerprint("theorem", SECOND)
        assert [a["approach"] for a in migrated.attempts(fingerprint=first_fp)] == ["first route"]
        assert [a["approach"] for a in migrated.attempts(fingerprint=second_fp)] == ["second route"]
        assert migrated.get(first_fp)["verdict"] == "false_claimed"
        assert migrated.get(second_fp) is None
        assert Memory(cfg, store).node_fp(store.get(second.id)) == second_fp
    finally:
        store.close()
