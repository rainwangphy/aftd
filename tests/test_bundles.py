"""Preload bundles (aftd/lean/bundles.py): a REPL imports only a chain that
says exactly what the knowledge base does, and the builder rebuilds from the
first bundle that does not."""
import re
import subprocess
from pathlib import Path
from types import SimpleNamespace

from aftd.lean import bundles as B


def cfg(tmp_path, **kw):
    base = dict(repl_bundle_dir=str(tmp_path / "bundles"), repl_bundle_size=3,
                repl_bundle_min_age_h=6, repl_bundle_min_batch=2, repl_bundle_max_per_run=10,
                repl_bundle_threads=1, repl_bundle_timeout=60, max_heartbeats=1000,
                max_rec_depth=100, lean_options={"autoImplicit": False})
    base.update(kw)
    return SimpleNamespace(**base)


class Node(SimpleNamespace):
    def source(self):
        return self.src


def nodes(n, created=0.0):
    return [Node(id=f"n{i}", src=f"theorem t{i} : True := trivial", created_at=created) for i in range(n)]


def fake_lean(calls, fail_on=None):
    """A stand-in for `lake env lean ... file -o out`: writes `out` unless the
    file holds `fail_on`, then reports an error on that line."""
    def run(cmd, **kw):
        src, out = Path(cmd[cmd.index("-o") - 1]), Path(cmd[cmd.index("-o") + 1])
        calls.append(src.read_text())
        text = src.read_text()
        if fail_on and fail_on in text:
            line = text.splitlines().index(fail_on) + 1
            return subprocess.CompletedProcess(cmd, 1, f"{src}:{line}:2: error: boom\n", "")
        out.write_bytes(b"olean")
        return subprocess.CompletedProcess(cmd, 0, "", "")
    return run


def make(tmp_path, monkeypatch, calls, fail_on=None, **kw):
    root = tmp_path / "lean"
    (root / ".lake/build/lib/lean/AFTD").mkdir(parents=True)
    (root / ".lake/build/lib/lean/AFTD/Prelude.olean").write_bytes(b"prelude")
    (root / "lean-toolchain").write_text("v4\n")
    monkeypatch.setattr(B.subprocess, "run", fake_lean(calls, fail_on))
    return B.Bundles(cfg(tmp_path, **kw), root, ["AFTD.Prelude"])


def log_of(ns):
    return [(n.id, n.source()) for n in ns]


def test_closers_end_what_the_source_leaves_open():
    src = "namespace Foo\nsection Bar\nnoncomputable section\nmutual\nend\n"
    assert B.closers(src) == ["end", "end Bar", "end Foo"]


def test_a_private_name_twice_starts_a_new_group():
    e = [("a", "private lemma h : True := trivial"), ("b", "theorem x : True := trivial"),
         ("c", "private lemma h : True := trivial")]
    assert [[i for i, _ in g] for g in B.group(e, 10)] == [["a", "b"], ["c"]]


def test_build_seals_only_old_nodes_and_the_repl_imports_them(tmp_path, monkeypatch):
    calls = []
    b = make(tmp_path, monkeypatch, calls)
    ns = nodes(8)
    young = {"n7": 1e9}  # first proved "now"
    msg = b.build(ns, young, now=1e9)
    assert "built 3 bundles" in msg and "hold 7 nodes" in msg
    entries, mods = b.preload(log_of(ns))
    assert [i for i, _ in entries] == [f"n{i}" for i in range(7)]
    assert mods == [b.read_chain()["bundles"][-1]["module"]]
    # each bundle imports the one before it, every node is a section of its own
    assert f"import {b.read_chain()['bundles'][0]['module']}" in calls[1]
    assert calls[0].count("\nsection\n") == 3


def test_too_few_waiting_builds_nothing(tmp_path, monkeypatch):
    calls = []
    b = make(tmp_path, monkeypatch, calls, repl_bundle_min_batch=5)
    assert "waiting to seal" in b.build(nodes(4), {}, now=1e9)
    assert calls == []


def test_a_changed_source_ends_the_prefix_and_is_rebuilt_from_there(tmp_path, monkeypatch):
    calls = []
    b = make(tmp_path, monkeypatch, calls)
    ns = nodes(9)
    b.build(ns, {}, now=1e9)
    ns[4].src = "theorem t4 : 1 = 1 := rfl"
    entries, _ = b.preload(log_of(ns))
    assert len(entries) == 3  # the first bundle only
    calls.clear()
    b.build(ns, {}, now=1e9)
    assert len(calls) == 2  # bundles 2 and 3, not 1
    assert len(b.preload(log_of(ns))[0]) == 9


def test_another_toolchain_or_prelude_uses_nothing(tmp_path, monkeypatch):
    calls = []
    b = make(tmp_path, monkeypatch, calls)
    ns = nodes(6)
    b.build(ns, {}, now=1e9)
    (b.root / ".lake/build/lib/lean/AFTD/Prelude.olean").write_bytes(b"rebuilt")
    assert b.preload(log_of(ns)) == ([], [])


def test_a_missing_olean_ends_the_prefix(tmp_path, monkeypatch):
    calls = []
    b = make(tmp_path, monkeypatch, calls)
    ns = nodes(6)
    b.build(ns, {}, now=1e9)
    b.module_file(b.read_chain()["bundles"][1]["module"], ".olean").unlink()
    assert len(b.preload(log_of(ns))[0]) == 3


def test_a_node_that_fails_in_a_bundle_cuts_it_and_the_chain_waits(tmp_path, monkeypatch):
    calls = []
    b = make(tmp_path, monkeypatch, calls, fail_on="theorem t4 : True := trivial")
    ns = nodes(9)
    msg = b.build(ns, {}, now=1e9)
    chain = b.read_chain()
    assert sum(len(x["nodes"]) for x in chain["bundles"]) == 4  # n0..n3
    assert chain["stuck"]["node"][0] == "n4"
    n = len(calls)
    assert "stuck at n4" in b.build(ns, {}, now=1e9)
    assert len(calls) == n  # not retried while n4 is unchanged
    ns[4].src = "theorem t4 : True := by trivial"
    b.build(ns, {}, now=1e9)
    assert len(b.preload(log_of(ns))[0]) == 9


def test_max_per_run_and_the_next_run_goes_on(tmp_path, monkeypatch):
    calls = []
    b = make(tmp_path, monkeypatch, calls)
    ns = nodes(9)
    b.build(ns, {}, now=1e9, max_bundles=1)
    assert len(b.preload(log_of(ns))[0]) == 3
    b.build(ns, {}, now=1e9)
    assert len(b.preload(log_of(ns))[0]) == 9


def test_old_bundle_files_are_removed_after_a_day(tmp_path, monkeypatch):
    calls = []
    b = make(tmp_path, monkeypatch, calls)
    ns = nodes(6)
    b.build(ns, {}, now=1e9)
    old = b.read_chain()["bundles"][1]["module"]
    ns[3].src = "theorem t3 : 2 = 2 := rfl"
    b.build(ns, {}, now=1e9)
    f = b.module_file(old, ".olean")
    assert f.exists()  # a REPL may still be reading it
    import os
    os.utime(f, (0, 0))
    b._gc(b.read_chain())
    assert not f.exists()


def test_gc_handles_a_dangling_bundle_symlink(tmp_path, monkeypatch):
    import os

    b = make(tmp_path, monkeypatch, [])
    directory = b.dir / B.PKG
    directory.mkdir(parents=True)
    stale = directory / "Bstale.olean"
    stale.symlink_to(tmp_path / "missing.olean")
    os.utime(stale, (0, 0), follow_symlinks=False)

    b._gc({"bundles": []})

    assert not stale.is_symlink()


def test_env_prefers_bundles_and_falls_back_to_modules(tmp_path, monkeypatch):
    from aftd.lean.env import LeanEnv

    env = LeanEnv.__new__(LeanEnv)
    env.log = lambda m: None
    env.bundles = SimpleNamespace(preload=lambda log: ([("n0", "x")], ["AFTDBundle.Bk"]))
    env._bundles_failed = False
    env._committed_log = lambda: [("n0", "x")]
    env.compiled_kb = lambda compact_imports: ([("m", "y")], ["AFTD.Kb.M"])
    assert env._preload() == ([("n0", "x")], ["AFTDBundle.Bk"])
    assert env._preload_failed() is True  # bundles failed: try the modules
    assert env._preload() == ([("m", "y")], ["AFTD.Kb.M"])
    assert env._preload_failed() is False  # the modules failed: replay


def test_moved_node_and_new_predecessor_leave_compiled_entries_intact(tmp_path, monkeypatch):
    calls = []
    b = make(tmp_path, monkeypatch, calls, repl_bundle_min_batch=1)
    ns = nodes(7)
    b.build(ns[:6], {}, now=1e9)
    reordered = [ns[6], *ns[1:6], ns[0]]
    log = log_of(reordered)
    entries, mods = b.preload(log)
    assert entries == log_of(ns[:6])
    assert mods == [b.read_chain()["bundles"][-1]["module"]]
    assert b.valid_prefix(log) == (2, 6)
    calls.clear()
    b.build(reordered, {"n6": 1e9}, now=1e9)
    assert not calls
    b.build(reordered, {}, now=1e9)
    assert len(calls) == 1 and "-- node n6" in calls[0] and "-- node n0" not in calls[0]
    assert b.preload(log)[0] == log_of(ns)


def test_reordered_log_does_not_hide_a_changed_or_removed_node(tmp_path, monkeypatch):
    b = make(tmp_path, monkeypatch, [])
    ns = nodes(7)
    b.build(ns[:6], {}, now=1e9)
    ns[4].src = "theorem t4 : 1 = 1 := rfl"
    assert b.preload(log_of([ns[6], *reversed(ns[:6])]))[0] == log_of(ns[:3])
    assert b.preload(log_of([ns[6], ns[5], *ns[:4]]))[0] == log_of(ns[:3])
    assert b.preload(log_of([*ns[:6], ns[0]])) == ([], [])
