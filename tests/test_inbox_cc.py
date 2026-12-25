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
  *codex_service_tier*) printf 'fast\n' ;;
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
                            env=env, capture_output=True, text=True, timeout=90)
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
            assert 'model_reasoning_effort="high"' in args
            assert 'service_tier="fast"' in args
            if target is None:
                assert "--add-dir" not in args
            else:
                assert "--add-dir" in args, f"{cache} Lean IR cache is not writable"
                assert args[args.index("--add-dir") + 1] == str(target.resolve().parent)


def test_drafts_while_every_slot_is_busy() -> None:
    """The blog drafts are made each hour even when no session can start."""
    import fcntl

    with tempfile.TemporaryDirectory(prefix="aftd-inbox-launcher-") as tmp:
        case = Path(tmp)
        root = case / "checkout"
        (root / "scripts").mkdir(parents=True)
        (root / "logs").mkdir()
        shutil.copy(ROOT / "scripts/inbox_cc.sh", root / "scripts/inbox_cc.sh")
        commands = case / "bin"
        commands.mkdir()
        executable(commands / "pgrep", "exit 1\n")
        calls = case / "calls"
        executable(commands / "aftd-python", f"""
echo "$*" >> '{calls}'
case "$*" in
  *cc_parallel*) echo 1 ;;
  *cc_agents*) echo codex ;;
esac
exit 0
""")
        executable(commands / "codex", "exit 0\n")
        env = dict(os.environ, AFTD_PYTHON=str(commands / "aftd-python"),
                   AFTD_CODEX=str(commands / "codex"),
                   PATH=str(commands) + os.pathsep + os.environ["PATH"])
        with open(root / "logs/.inbox-cc.1.lock", "w") as slot:
            fcntl.flock(slot, fcntl.LOCK_EX | fcntl.LOCK_NB)  # the one slot is taken
            result = subprocess.run(["zsh", str(root / "scripts/inbox_cc.sh")], cwd=root,
                                    env=env, capture_output=True, text=True, timeout=90)
        made = calls.read_text() if calls.exists() else ""
        assert result.returncode == 0, result.stderr
        assert "-m aftd blog draft" in made, made
        assert "inbox due" not in made, made  # and no session was started


def test_codex_due_beside_a_claude_session() -> None:
    """A Claude Code session at work does not count against Codex: its deep
    items are Codex's alone (2 November: IN-477 waited behind one)."""
    import fcntl

    with tempfile.TemporaryDirectory(prefix="aftd-inbox-launcher-") as tmp:
        case = Path(tmp)
        root = case / "checkout"
        (root / "scripts").mkdir(parents=True)
        (root / "logs").mkdir()
        shutil.copy(ROOT / "scripts/inbox_cc.sh", root / "scripts/inbox_cc.sh")
        (root / "scripts/claude_inbox.md").write_text("You are Claude Code.\n")
        commands = case / "bin"
        commands.mkdir()
        executable(commands / "pgrep", "exit 1\n")
        calls = case / "calls"
        executable(commands / "aftd-python", f"""
echo "$*" >> '{calls}'
case "$*" in
  *cc_parallel*) echo 2 ;;
  *cc_agents*) echo claude codex ;;
  *'inbox due'*) exit 1 ;;
esac
exit 0
""")
        executable(commands / "codex", "exit 0\n")
        env = dict(os.environ, AFTD_PYTHON=str(commands / "aftd-python"),
                   AFTD_CODEX=str(commands / "codex"),
                   PATH=str(commands) + os.pathsep + os.environ["PATH"])
        with open(root / "logs/.inbox-cc.1.lock", "w") as slot:
            fcntl.flock(slot, fcntl.LOCK_EX | fcntl.LOCK_NB)  # Claude Code's slot is at work
            subprocess.run(["zsh", str(root / "scripts/inbox_cc.sh")], cwd=root,
                           env=env, capture_output=True, text=True, timeout=90)
        made = calls.read_text() if calls.exists() else ""
        assert "inbox due --busy 0 --agent codex" in made, made


def test_out_of_credits_moves_to_the_next_account() -> None:
    """ "Your workspace is out of credits" (exit 1) is that account's limit: the
    next session runs on the other one (2026-12-24: 200 failed starts in 75 minutes)."""
    with tempfile.TemporaryDirectory(prefix="aftd-inbox-launcher-") as tmp:
        for end, moved in (("ERROR: Your workspace is out of credits. Add credits to continue.", True),
                           ("ERROR: stream disconnected", False)):
            case = Path(tmp) / str(moved)
            root = case / "checkout"
            (root / "scripts").mkdir(parents=True)
            for f in ("inbox_cc.sh", "codex_account.sh"):
                shutil.copy(ROOT / "scripts" / f, root / "scripts" / f)
            (root / "scripts/claude_inbox.md").write_text("You are Claude Code.\n")
            commands = case / "bin"
            commands.mkdir()
            executable(commands / "pgrep", "exit 1\n")
            executable(commands / "aftd-python", f"""
case "$*" in
  *codex_homes*) printf '{case}/.codex-a\n{case}/.codex-b\n' ;;
  *cc_parallel*) echo 1 ;;
  *cc_agents*) echo codex ;;
  *cc_session_minutes*) echo 1 ;;
  *'inbox due'*) echo test item ;;
esac
exit 0
""")
            executable(commands / "codex", f"echo '{end}'\nexit 1\n")
            env = dict(os.environ, AFTD_PYTHON=str(commands / "aftd-python"),
                       AFTD_CODEX=str(commands / "codex"),
                       PATH=str(commands) + os.pathsep + os.environ["PATH"])
            subprocess.run(["zsh", str(root / "scripts/inbox_cc.sh")], cwd=root,
                           env=env, capture_output=True, text=True, timeout=90)
            log = "\n".join(f.read_text() for f in (root / "logs").glob("inbox-cc-*.log"))
            assert "exited 1" in log, log
            assert (root / "logs/.codex-limited.codex-a").exists() == moved, log
            assert ("the next sessions run on codex-b" in log) == moved, log


def test_claude_code_on_a_set_model() -> None:
    """`claude_model` and `claude_effort` reach the CLI, and that model's limit
    is waited out: there is no other to go on to."""
    with tempfile.TemporaryDirectory(prefix="aftd-inbox-launcher-") as tmp:
        case = Path(tmp)
        root = case / "checkout"
        (root / "scripts").mkdir(parents=True)
        for f in ("inbox_cc.sh", "claude_model.sh"):
            shutil.copy(ROOT / "scripts" / f, root / "scripts" / f)
        (root / "scripts/claude_inbox.md").write_text("You are Claude Code.\n")
        commands = case / "bin"
        commands.mkdir()
        executable(commands / "pgrep", "exit 1\n")
        executable(commands / "aftd-python", """
case "$*" in
  *cc_parallel*) echo 1 ;;
  *cc_agents*) echo claude claude ;;
  *cc_session_minutes*) echo 1 ;;
  *claude_model*) echo claude-opus-5-6 ;;
  *claude_effort*) echo high ;;
  *'inbox due'*) echo test item ;;
esac
exit 0
""")
        capture = case / "args"
        executable(commands / "claude", f"""printf '%s\\0' "$@" > '{capture}'
echo "You've hit your Opus limit - resets Jan 1, 6am (Asia/Singapore)"
""")
        env = dict(os.environ, AFTD_PYTHON=str(commands / "aftd-python"),
                   AFTD_CLAUDE=str(commands / "claude"),
                   PATH=str(commands) + os.pathsep + os.environ["PATH"])
        subprocess.run(["zsh", str(root / "scripts/inbox_cc.sh")], cwd=root,
                       env=env, capture_output=True, text=True, timeout=90)
        args = capture.read_text().split("\0")
        assert args[args.index("--model") + 1] == "claude-opus-5-6", args
        assert args[args.index("--effort") + 1] == "high", args
        assert "WebSearch" in args
        assert (root / "logs/.inbox-cc.limited.claude").exists()


def test_the_release_holds_sessions_off_and_the_explanations_do_not() -> None:
    import re
    pattern = re.search(r'pgrep -f "([^"]+)"', (ROOT / "scripts/inbox_cc.sh").read_text()).group(1)
    held = lambda args: bool(re.search(pattern, args))  # noqa: E731
    assert held("zsh scripts/daily.sh --step publish")
    assert held("zsh scripts/daily.sh --step weekly")
    assert held("/opt/miniconda3/bin/python3 /srv/aftd/scripts/publish.py --push")
    assert not held("zsh scripts/daily.sh --step explain")
    # A process that only mentions one (22 October).
    assert not held("zsh -c zsh scripts/daily.sh --step publish; echo done")


if __name__ == "__main__":
    test_the_release_holds_sessions_off_and_the_explanations_do_not()
    test_codex_due_beside_a_claude_session()
    test_codex_can_write_lean_ir_cache()
    test_drafts_while_every_slot_is_busy()
    test_out_of_credits_moves_to_the_next_account()
    test_claude_code_on_a_set_model()
    print("ALL PASSED")
