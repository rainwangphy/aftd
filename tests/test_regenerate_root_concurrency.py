"""Concurrent root updates must use distinct temporary files."""

from concurrent.futures import ThreadPoolExecutor
import os
import threading

from aftd.lean.env import LeanEnv


def test_concurrent_root_writes_use_distinct_temporary_files(tmp_path, monkeypatch):
    env = object.__new__(LeanEnv)
    env.root = tmp_path
    env._domain_of = lambda _name: ""
    barrier = threading.Barrier(2)
    replace = os.replace

    def simultaneous_replace(src, dst):
        barrier.wait(timeout=5)
        replace(src, dst)

    monkeypatch.setattr("aftd.lean.env.os.replace", simultaneous_replace)
    with ThreadPoolExecutor(max_workers=2) as pool:
        results = [pool.submit(env.regenerate_root, [name]) for name in ("alpha", "beta")]
        for result in results:
            assert result.result(timeout=10) == tmp_path / "AFTD.lean"

    root = (tmp_path / "AFTD.lean").read_text()
    assert root in {
        "import AFTD.Prelude\n\n-- unclassified\nimport AFTD.Kb.Alpha\n",
        "import AFTD.Prelude\n\n-- unclassified\nimport AFTD.Kb.Beta\n",
    }
    assert not list(tmp_path.glob(".AFTD.lean.*.tmp"))
