"""Pushing when the remote has moved on: what is merged, combined, refused.

Throwaway repositories stand in for this one, its remote and a checkout
elsewhere. The things checked are the ones that would lose someone's work:
another session's uncommitted edits, a commit pushed from elsewhere, an
import or a News entry one side added.
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd import gitsync  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    if not cond:
        FAILS += 1


def put(root: Path, rel: str, text: str) -> None:
    p = root / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text, encoding="utf-8")


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *args],
                          cwd=repo, capture_output=True, text=True, check=True).stdout


def root_file(*domains: tuple[str, list[str]]) -> str:
    lines = ["import AFTD.Prelude"]
    for d, mods in domains:
        lines += ["", f"-- {d}"] + [f"import AFTD.Kb.{m}" for m in sorted(mods)]
    return "\n".join(lines) + "\n"


def news(*titles: str, **extra) -> str:
    return json.dumps({"about": "x", **extra,
                       "entries": [{"date": "2026-10-01", "kind": "note", "title": t}
                                   for t in titles]}, indent=1) + "\n"


def main() -> int:
    print("root import file")
    base = root_file(("tcs", ["A", "B"]))
    ours = root_file(("tcs", ["A", "B", "C"]))           # we added C
    theirs = root_file(("tcs", ["A"]), ("physics", ["P"]))  # they retired B, added P
    got = gitsync.merge_imports(base, ours, theirs)
    check("both sides' additions are kept, a removal is honoured",
          got == root_file(("physics", ["P"]), ("tcs", ["A", "C"])), got)
    got = gitsync.merge_imports(None, root_file(("unclassified", ["U"]), ("tcs", ["A"])),
                                root_file(("tcs", ["B"])))
    check("written as regenerate_root writes it, unclassified last",
          got == root_file(("tcs", ["A", "B"]), ("unclassified", ["U"])), got)

    print("news")
    got = json.loads(gitsync.merge_news(news("b", "a"), news("ours", "b", "a"),
                                        news("b", "theirs", "a")))
    check("an entry either side added is kept, where it stood",
          [e["title"] for e in got["entries"]] == ["ours", "b", "theirs", "a"], str(got))
    got = json.loads(gitsync.merge_news(news("b", "a"), news("b"), news("b", "a", about="y")))
    check("an entry either side removed stays removed, their other edits kept",
          [e["title"] for e in got["entries"]] == ["b"] and got["about"] == "y", str(got))
    daily = lambda t: {"date": "2026-10-07", "kind": "daily", "title": t}  # noqa: E731
    o = json.dumps({"entries": [daily("ours: 3 proved")]})
    t = json.dumps({"entries": [daily("theirs: 2 proved")]})
    got = json.loads(gitsync.merge_news(json.dumps({"entries": []}), o, t))
    check("one daily entry per day, ours", [e["title"] for e in got["entries"]]
          == ["ours: 3 proved"], str(got))

    print("catch up and push")
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        git(t, "init", "-q", "--bare", "-b", "master", "origin.git")
        git(t, "clone", "-q", str(t / "origin.git"), "here")
        here = t / "here"
        put(here, "lean/AFTD.lean", base)
        put(here, "platform/web/news.json", news("b", "a"))
        put(here, "notes.md", "one\n")
        put(here, "wip.md", "committed\n")
        git(here, "add", "-A")
        git(here, "commit", "-q", "-m", "init")
        git(here, "push", "-q", "origin", "master")
        git(t, "clone", "-q", str(t / "origin.git"), "elsewhere")
        there = t / "elsewhere"
        logs: list[str] = []

        # Elsewhere: a new file and edits to both machine-written files.
        put(there, "aftd/new.py", "x = 1\n")
        put(there, "lean/AFTD.lean", theirs)
        put(there, "platform/web/news.json", news("b", "theirs", "a"))
        git(there, "add", "-A")
        git(there, "commit", "-q", "-m", "Pushed from elsewhere")
        git(there, "push", "-q", "origin", "master")
        # Here: a commit touching the same two files, and someone's uncommitted work.
        put(here, "lean/AFTD.lean", ours)
        put(here, "platform/web/news.json", news("ours", "b", "a"))
        git(here, "commit", "-q", "-am", "Daily")
        put(here, "wip.md", "half done\n")
        ok = gitsync.push(here, logs.append)
        check("a push behind the remote merges first, then goes through",
              ok and git(here, "rev-parse", "HEAD") == git(here, "rev-parse", "origin/master"),
              "\n".join(logs))
        check("their new file arrives", (here / "aftd/new.py").is_file())
        check("the import file is combined",
              (here / "lean/AFTD.lean").read_text() == root_file(("physics", ["P"]), ("tcs", ["A", "C"])))
        check("so are the News entries",
              [e["title"] for e in json.loads((here / "platform/web/news.json").read_text())["entries"]]
              == ["ours", "b", "theirs", "a"])
        check("uncommitted work here is untouched and uncommitted",
              (here / "wip.md").read_text() == "half done\n"
              and git(here, "status", "--porcelain").strip() == "M wip.md")

        # A real conflict: refused, nothing lost.
        git(there, "pull", "-q", "origin", "master")
        put(there, "notes.md", "theirs\n")
        git(there, "commit", "-q", "-am", "Their notes")
        git(there, "push", "-q", "origin", "master")
        put(here, "notes.md", "ours\n")
        git(here, "commit", "-q", "-am", "Our notes")
        head = git(here, "rev-parse", "HEAD")
        logs.clear()
        ok = gitsync.push(here, logs.append)
        check("a conflict elsewhere is refused, not forced",
              not ok and git(here, "rev-parse", "HEAD") == head
              and (here / "notes.md").read_text() == "ours\n"
              and "notes.md" in "\n".join(logs), "\n".join(logs))
        check("and leaves no merge half done",
              not (here / ".git" / "MERGE_HEAD").exists()
              and (here / "wip.md").read_text() == "half done\n")

        # An incoming change to a file with uncommitted edits here: refused, untouched.
        git(here, "reset", "-q", "--hard", "HEAD~1")
        put(here, "wip.md", "half done\n")
        git(there, "pull", "-q", "origin", "master")
        put(there, "wip.md", "changed there\n")
        git(there, "commit", "-q", "-am", "Their wip")
        git(there, "push", "-q", "origin", "master")
        logs.clear()
        ok = gitsync.catch_up(here, logs.append)
        check("a change to a file someone is editing here waits",
              not ok and (here / "wip.md").read_text() == "half done\n", "\n".join(logs))

    print(f"\n{'ALL PASSED' if not FAILS else str(FAILS) + ' FAILED'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
