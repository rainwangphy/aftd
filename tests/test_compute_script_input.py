"""The compute command reports unreadable input without a traceback."""

import argparse

import pytest

from aftd import cli, sandbox
from aftd.config import Config


@pytest.mark.parametrize("long_run", [0, 1])
@pytest.mark.parametrize("invalid_bytes", [False, True])
def test_unreadable_compute_script(tmp_path, monkeypatch, capsys, long_run, invalid_bytes):
    script = tmp_path / "input.py"
    if invalid_bytes:
        script.write_bytes(b"\xff")
    cfg = Config()
    cfg.db_path = tmp_path / "kb.sqlite3"
    cfg.long_compute_parallel = 1
    monkeypatch.setattr(sandbox, "engine", lambda *args: sandbox.Engine("python", "unused", 1))
    monkeypatch.setattr(sandbox, "run_python", lambda *args, **kwargs: pytest.fail("ran script"))
    args = argparse.Namespace(script=str(script), question="q", about="", topic="",
                              channel="computation", agent="operator:codex", timeout=1,
                              mem_mb=0, threads=0, sage=False, long=long_run)

    assert cli.cmd_compute(args, cfg) == 1
    assert "cannot read compute script" in capsys.readouterr().out
    assert not cfg.db_path.exists()
