"""Run the inbox launcher with stub agents and a temporary Lean build cache."""

from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent


def executable(path: Path, body: str) -> None:
    path.write_text("#!/bin/sh\n" + body)
    path.chmod(0o755)


def launch(case: Path, cache: str) -> tuple[list[str], Path | None]:
    root = case / "checkout"
    (root / "scripts").mkdir(parents=True)
    shutil.copy(ROOT / "scripts/inbox_cc.sh", root / "scripts/inbox_cc.sh")
    (root / "scripts/claude_inbox.md").write_text("You are Claude Code.\n")
    ir = root / "lean/.lake/build/ir"
    target = None
    if cache != "missing":
        ir.parent.mkdir(parents=True)
        if cache == "external":
            target = case / "external IR cache"
            target.mkdir()
            ir.symlink_to(target, target_is_directory=True)
        else:
            ir.mkdir()
            target = ir

    commands = case / "bin"
    commands.mkdir()
    executable(commands / "pgrep", "exit 1\n")
    executable(commands / "aftd-python", """
case "$*" in
  *cc_parallel*) printf '1\n' ;;
  *cc_agents*) printf 'codex\n' ;;
  *cc_session_minutes*) printf '1\n' ;;
  *codex_model*) printf 'test-model\n' ;;
  *codex_effort*) printf 'high\n' ;;
  *'inbox due'*) printf 'test item\n' ;;
esac
exit 0
""")
    capture = case / "codex-args"
    executable(commands / "codex", 'printf "%s\\0" "$@" > "$AFTD_TEST_CAPTURE"\n')
    env = dict(os.environ, AFTD_PYTHON=str(commands / "aftd-python"),
               AFTD_CODEX=str(commands / "codex"), AFTD_TEST_CAPTURE=str(capture),
               PATH=str(commands) + os.pathsep + os.environ["PATH"])
    result = subprocess.run(["zsh", str(root / "scripts/inbox_cc.sh")], cwd=root,
                            env=env, capture_output=True, text=True, timeout=15)
    logs = "\n".join(p.read_text() for p in (root / "logs").glob("inbox-cc-*.log"))
    assert result.returncode == 0, result.stderr + logs
    assert capture.exists(), result.stderr + logs
    return capture.read_bytes().decode().split("\0")[:-1], target


def test_codex_can_write_lean_ir_cache() -> None:
    with tempfile.TemporaryDirectory(prefix="aftd-inbox-launcher-") as tmp:
        for cache in ("external", "local", "missing"):
            args, target = launch(Path(tmp) / cache, cache)
            assert args[:3] == ["--search", "exec", "--approve-for-me"]
            assert "sandbox_workspace_write.network_access=true" in args
            if target is None:
                assert "--add-dir" not in args
            else:
                assert "--add-dir" in args, f"{cache} Lean IR cache is not writable"
                assert args[args.index("--add-dir") + 1] == str(target.resolve())


if __name__ == "__main__":
    test_codex_can_write_lean_ir_cache()
    print("ALL PASSED")
