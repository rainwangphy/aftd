"""Stale generated headers are repaired only inside a verified preload build."""

import fcntl
import pytest

from aftd.config import Config
from aftd.kb.knowledge_base import KnowledgeBase
from aftd.kb.store import Store


@pytest.fixture
def cached_kb(tmp_path):
    cfg = Config()
    cfg.lean_dir = tmp_path / "lean"
    store = Store(tmp_path / "kb.sqlite3")
    kb = KnowledgeBase.open(cfg, store)
    nodes = [store.add_node(name=name, kind="theorem", topic="algorithms",
                            statement=f"theorem {name} : True", proof="by trivial",
                            status="proved") for name in ("cached_a", "cached_b")]
    for node in nodes:
        path = kb.env.node_path(node.name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(kb.env.node_text(node, kb._module_deps(node)))
    path = kb.env.node_path(nodes[1].name)
    original = path.read_text().replace("import AFTD.Prelude\n",
        "import AFTD.Prelude\nimport Unverified.Extra\n")
    path.write_text(original)
    modules = [kb.env.node_module(n.name) for n in store.proved_in_order()]
    yield kb, store, nodes, path, original, modules
    store.close()


def test_plain_lookup_does_not_repair_headers(cached_kb):
    kb, _, _, path, original, modules = cached_kb
    assert [m for _, _, m in kb.compiled_log()] == modules[:1]
    assert path.read_text() == original


def test_successful_build_reconciles_imports_without_changing_proof(cached_kb, monkeypatch):
    kb, store, nodes, path, original, modules = cached_kb
    recorded = [store.get(n.id).source() for n in nodes]
    builds = []

    def build(targets, timeout=None):
        builds.append(list(targets))
        text = path.read_text()
        assert "import Unverified.Extra" not in text
        assert text.split("/-!", 1)[1] == original.split("/-!", 1)[1]
        # The file replacement and this verification share the global lock.
        with open(kb.env.root / ".lake/aftd-build.lock", "a") as fh:
            with pytest.raises(BlockingIOError):
                fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return True, ""

    monkeypatch.setattr(kb.env, "_lake_build_locked", build)
    loaded, imported = kb.env.compiled_kb()
    assert builds == [modules]
    assert imported == modules
    assert [source for _, source in loaded] == recorded
    assert [store.get(n.id).source() for n in nodes] == recorded
    assert all(store.get(n.id).status == "proved" for n in nodes)
    assert "Unverified.Extra" not in path.read_text()
    assert not kb.env._repair_preload_imports
    assert not kb.env._preload_import_repairs


@pytest.mark.parametrize("raises", [False, True])
def test_failed_build_restores_original_header(cached_kb, monkeypatch, raises):
    kb, _, _, path, original, _ = cached_kb
    calls = []

    def build(targets, timeout=None):
        calls.append(list(targets))
        if len(calls) == 1:  # the retry runs on the rolled-back prefix
            assert "Unverified.Extra" not in path.read_text()
        if raises:
            raise RuntimeError("build failed")
        return False, "build failed"

    monkeypatch.setattr(kb.env, "_lake_build_locked", build)
    if raises:
        with pytest.raises(RuntimeError, match="build failed"):
            kb.env.compiled_kb()
    else:
        assert kb.env.compiled_kb() == ([], [])
    assert path.read_text() == original
    assert not kb.env._repair_preload_imports
    assert not kb.env._preload_import_repairs


def test_changed_proof_is_rewritten_from_the_store(cached_kb, monkeypatch):
    # A raced accept left the module with another proof than the store's: the
    # store's is written back and built, and the prefix goes on past it.
    kb, store, nodes, path, original, modules = cached_kb
    changed = original.replace("by trivial", "by exact True.intro")
    path.write_text(changed)
    builds = []

    def build(targets, timeout=None):
        builds.append(list(targets))
        assert "by exact True.intro" not in path.read_text()
        return True, ""

    monkeypatch.setattr(kb.env, "_lake_build_locked", build)
    _, imported = kb.env.compiled_kb()
    assert imported == modules
    assert builds == [modules]
    assert path.read_text() == kb.env.node_text(nodes[1], kb._module_deps(nodes[1]))
    assert store.get(nodes[1].id).proof == nodes[1].proof


def test_failed_rewrite_is_rolled_back_and_the_prefix_ends_there(cached_kb, monkeypatch):
    kb, _, _, path, original, modules = cached_kb
    changed = original.replace("by trivial", "by exact True.intro")
    path.write_text(changed)
    builds = []

    def build(targets, timeout=None):
        builds.append(list(targets))
        return len(builds) > 1, "error in the rewritten module"

    monkeypatch.setattr(kb.env, "_lake_build_locked", build)
    _, imported = kb.env.compiled_kb()
    # Not nothing compiled: the retry without the rewrite keeps the prefix.
    assert builds == [modules, modules[:1]]
    assert imported == modules[:1]
    assert path.read_text() == changed
    assert not kb.env._preload_import_repairs


def test_rewrite_never_imports_past_the_prefix(cached_kb, monkeypatch):
    # The store's proof uses a helper proved later in the replay order: its
    # module would declare what the replay declares again.
    kb, store, nodes, path, original, modules = cached_kb
    helper = store.add_node(name="later_helper", kind="theorem", topic="algorithms",
                            statement="theorem later_helper : True", proof="by trivial",
                            status="proved")
    store.add_edge(helper.id, nodes[1].id)
    changed = original.replace("by trivial", "by exact True.intro")
    path.write_text(changed)
    monkeypatch.setattr(kb.env, "_lake_build_locked", lambda targets, timeout=None: (True, ""))
    _, imported = kb.env.compiled_kb()
    assert imported == modules[:1]
    assert path.read_text() == changed


def test_rollback_preserves_a_newer_file_change(cached_kb, monkeypatch):
    kb, _, _, path, _, _ = cached_kb
    newer = "a concurrent writer replaced the file\n"

    def build(targets, timeout=None):
        path.write_text(newer)
        return False, "build failed"

    monkeypatch.setattr(kb.env, "_lake_build_locked", build)
    assert kb.env.compiled_kb() == ([], [])
    assert path.read_text() == newer


def test_body_change_between_lookup_and_repair_is_rejected(cached_kb, monkeypatch):
    kb, _, _, path, original, modules = cached_kb
    changed = original.replace("by trivial", "by exact True.intro")
    repair = kb.env.repair_preload_imports

    def racing_repair(target, expected, checked):
        target.write_text(changed)
        return repair(target, expected, checked)

    monkeypatch.setattr(kb.env, "repair_preload_imports", racing_repair)
    monkeypatch.setattr(kb.env, "_lake_build_locked", lambda targets, timeout=None: (True, ""))
    _, imported = kb.env.compiled_kb()
    assert imported == modules[:1]
    assert path.read_text() == changed


def test_repair_keeps_the_existing_subset_of_declared_imports(cached_kb, monkeypatch):
    kb, store, nodes, path, _, modules = cached_kb
    helper = store.add_node(name="late_helper", kind="theorem", topic="algorithms",
                            statement="theorem late_helper : True", proof="by trivial",
                            status="proved")
    store.add_edge(helper.id, nodes[1].id)
    helper_path = kb.env.node_path(helper.name)
    helper_path.write_text(kb.env.node_text(helper, kb._module_deps(helper)))
    all_modules = [kb.env.node_module(n.name) for n in store.proved_in_order()]
    builds = []

    def build(targets, timeout=None):
        builds.append(list(targets))
        assert "LateHelper" not in path.read_text()
        assert "Unverified.Extra" not in path.read_text()
        return True, ""

    monkeypatch.setattr(kb.env, "_lake_build_locked", build)
    _, imported = kb.env.compiled_kb()
    assert builds == [all_modules]
    assert imported == all_modules
    assert "LateHelper" not in path.read_text()


def test_import_after_module_comment_is_not_admitted(cached_kb, monkeypatch):
    kb, _, _, path, original, modules = cached_kb
    extra = "import Unverified.Extra\n"
    interleaved = original.replace(extra, "").replace("-/\n", "-/\n\n" + extra, 1)
    path.write_text(interleaved)
    builds = []

    def build(targets, timeout=None):
        builds.append(list(targets))
        return True, ""

    monkeypatch.setattr(kb.env, "_lake_build_locked", build)
    _, imported = kb.env.compiled_kb()
    assert imported == modules[:1]
    assert builds == [modules[:1]]
    assert path.read_text() == interleaved


def test_preload_imports_no_more_modules_than_the_map_limit_allows(cached_kb, monkeypatch):
    # Past vm.max_map_count a REPL cannot start a thread (2026-11-06): the
    # modules beyond the cap are replayed instead of imported.
    kb, _, _, _, _, modules = cached_kb
    from aftd.lean import env as env_module
    monkeypatch.setattr(kb.env, "_lake_build_locked", lambda targets, timeout=None: (True, ""))
    kb.cfg.repl_base_maps, kb.cfg.repl_map_margin = 100, 0
    monkeypatch.setattr(env_module, "_max_map_count", lambda: 101)
    loaded, imported = kb.env.compiled_kb()
    assert imported == modules[:1] and len(loaded) == 1
    monkeypatch.setattr(env_module, "_max_map_count", lambda: None)
    _, imported = kb.env.compiled_kb()
    assert imported == modules
