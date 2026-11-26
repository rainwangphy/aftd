"""Computation records retain the final result of verbose searches."""

import argparse
import sys

from aftd import cli, sandbox
from aftd.agents import tools
from aftd.config import Config
from aftd.kb import Store


def long_result():
    return sandbox.RunResult(True, "start\n" + "x" * 20000 + "\nfinal counterexample", "", 0, 1)


def test_command_records_end_of_output(tmp_path, monkeypatch, capsys):
    script = tmp_path / "search.py"
    script.write_text("print(1)")
    cfg = Config()
    cfg.db_path = tmp_path / "kb.sqlite3"
    monkeypatch.setattr(sandbox, "engine", lambda *args: sandbox.Engine("python", sys.executable, 1))
    monkeypatch.setattr(sandbox, "run_python", lambda *args, **kwargs: long_result())
    args = argparse.Namespace(script=str(script), question="q", about="", topic="",
                              channel="computation", agent="operator:codex", timeout=1,
                              mem_mb=0, threads=0, sage=False, long=0)

    assert cli.cmd_compute(args, cfg) == 0
    row = Store(cfg.db_path).conn.execute("SELECT json_extract(meta,'$.output') FROM attempts").fetchone()
    assert "start" in row[0] and "final counterexample" in row[0]
    assert "final counterexample" in capsys.readouterr().out


def test_agent_records_end_of_output(monkeypatch):
    class Memory:
        def record_attempt(self, **kwargs):
            self.output = kwargs["meta"]["output"]
            return 1

    monkeypatch.setattr(tools, "computing", lambda cfg: True)
    monkeypatch.setattr(tools, "sage_configured", lambda cfg: False)
    monkeypatch.setattr(tools, "engine", lambda *args: sandbox.Engine("python", sys.executable, 1))
    monkeypatch.setattr(tools, "run_python", lambda *args, **kwargs: long_result())
    memory = Memory()
    tool = tools.compute_tool(memory, Config(), agent="test")

    result = tool.fn({"question": "q", "code": "print(1)"})
    assert "start" in memory.output and "final counterexample" in memory.output
    assert "final counterexample" in result.content
