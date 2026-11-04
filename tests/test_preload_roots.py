"""A compact preload must still import every compiled module transitively."""

from contextlib import nullcontext

from aftd.config import Config
from aftd.lean.env import LeanEnv


def test_preload_roots_preserve_the_compiled_import_closure(tmp_path):
    cfg = Config()
    cfg.lean_dir = str(tmp_path)
    env = LeanEnv(cfg)
    modules = ["AFTD.A", "AFTD.B", "AFTD.C", "AFTD.D"]
    for module, source in {
        "AFTD.A": "import Mathlib\n\ntheorem a : True := trivial\n",
        "AFTD.B": "import AFTD.A\n\ntheorem b : True := a\n",
        "AFTD.C": "import AFTD.B\nimport AFTD.A\n\ntheorem c : True := b\n",
        "AFTD.D": "import Mathlib\n\n/-\nimport AFTD.C\n-/\n",
    }.items():
        path = env.module_source(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)

    assert env._preload_roots(modules) == ["AFTD.C", "AFTD.D"]


def test_preload_roots_fall_back_for_missing_sources_or_cycles(tmp_path):
    cfg = Config()
    cfg.lean_dir = str(tmp_path)
    env = LeanEnv(cfg)
    modules = ["AFTD.A", "AFTD.B"]
    a, b = (env.module_source(module) for module in modules)
    a.parent.mkdir(parents=True, exist_ok=True)
    a.write_text("import AFTD.B\n")
    assert env._preload_roots(modules) == modules
    b.write_text("import AFTD.A\n")
    assert env._preload_roots(modules) == modules


def test_compact_preload_builds_and_marks_the_whole_prefix(tmp_path, monkeypatch):
    cfg = Config()
    cfg.lean_dir = str(tmp_path)
    entries = [("a", "theorem a : True := trivial", "AFTD.A"),
               ("b", "theorem b : True := a", "AFTD.B")]
    env = LeanEnv(cfg, compiled_log=lambda: entries)
    for module, text in [("AFTD.A", "import Mathlib\n"),
                         ("AFTD.B", "import AFTD.A\n")]:
        path = env.module_source(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    monkeypatch.setattr(env, "_build_guard", nullcontext)
    builds = []
    monkeypatch.setattr(env, "_lake_build_locked",
                        lambda mods, timeout: (builds.append(mods) or True, ""))

    loaded, imports = env.compiled_kb(compact_imports=True)
    assert builds == [["AFTD.A", "AFTD.B"]]
    assert loaded == [(name, source) for name, source, _ in entries]
    assert imports == ["AFTD.B"]
