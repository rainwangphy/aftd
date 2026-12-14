"""Publishing to the public repository: what is mirrored, what is refused.

No Lean, no API key, no database: a fake source tree, a snapshot dict and a
throwaway git repository stand in for the real ones. The things checked are
the ones a reader of the public repository would be misled by -- a renamed
declaration's old module left behind, a module `lake build` never checks, a
file someone added there by hand deleted, a commit made on top of edits nobody
reviewed.
"""

from __future__ import annotations

import gzip
import json
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))

from publish import (  # noqa: E402
    Changes,
    PublishError,
    check_lean,
    message,
    mirror_dir,
    publish,
)

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(
        ("  PASS  " if cond else "  FAIL  ")
        + label
        + (f"   {detail}" if detail and not cond else "")
    )
    if not cond:
        FAILS += 1


def put(root: Path, rel: str, text: str = "x") -> None:
    p = root / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text, encoding="utf-8")


def decl(name: str, domain: str = "tcs", **kw) -> dict:
    d = {"name": name, "domain": domain, "informal": f"about {name}",
         "lean_path": f"lean/AFTD/Kb/Tcs/{name.title().replace('_', '')}.lean"}
    d.update(kw)
    return d


def snap(*decls: dict, generated: str = "2026-09-29T00:00:00Z") -> dict:
    return {
        "schema": 1, "generated": generated,
        "totals": {"declarations": len(decls), "theorems": len(decls), "definitions": 0},
        "domains": [{"name": "tcs", "title": "Theoretical Computer Science"}],
        "declarations": list(decls),
    }


def source_tree(root: Path, names: list[str]) -> None:
    """A private repository with platform/ and a Lean project holding `names`."""
    put(root, "platform/README.md", "# public\n")
    put(root, "platform/web/build.py", "print('build')\n")
    put(root, "platform/web/__pycache__/build.cpython-310.pyc", "cache")
    put(root, "platform/web/data/kb.json", "{}")  # a local preview, never mirrored
    put(root, "platform/.github/workflows/site.yml", "name: site\n")
    put(root, "lean/lakefile.toml", "name = \"AFTD\"\n")
    put(root, "lean/lean-toolchain", "leanprover/lean4:v4.33.1\n")
    put(root, "lean/AFTD/Prelude.lean", "import Mathlib\n")
    put(root, "lean/AFTD/Scratch/Tmp.lean", "scratch")  # never published
    put(root, "lean/.lake/build/x", "build")
    mods = []
    for n in names:
        mod = n.title().replace("_", "")
        put(root, f"lean/AFTD/Kb/Tcs/{mod}.lean", f"theorem {n} : True := trivial\n")
        mods.append(f"import AFTD.Kb.Tcs.{mod}")
    put(root, "lean/AFTD.lean", "import AFTD.Prelude\n" + "\n".join(mods) + "\n")


def git(repo: Path, *args: str) -> str:
    return subprocess.run(
        ["git", "-c", "user.name=t", "-c", "user.email=t@t", *args],
        cwd=repo, capture_output=True, text=True, check=True,
    ).stdout


def main() -> int:
    print("mirror")
    with tempfile.TemporaryDirectory() as tmp:
        src, dst = Path(tmp) / "src", Path(tmp) / "dst"
        put(src, "a.txt", "1")
        put(src, "sub/b.txt", "2")
        put(src, "__pycache__/c.pyc", "cache")
        put(dst, "a.txt", "old")
        put(dst, "stale.txt", "gone")
        put(dst, "sub/old/d.txt", "gone")
        ch = mirror_dir(src, dst, "root")
        check("a changed file is updated", (dst / "a.txt").read_text() == "1"
              and ch.updated == ["root/a.txt"], str(ch))
        check("a new file is added", ch.added == ["root/sub/b.txt"], str(ch))
        check("a file gone from the source is deleted there",
              not (dst / "stale.txt").exists()
              and sorted(ch.removed) == ["root/stale.txt", "root/sub/old/d.txt"], str(ch))
        check("an emptied directory goes too", not (dst / "sub" / "old").exists())
        check("caches are not mirrored", not (dst / "__pycache__").exists())
        again = mirror_dir(src, dst, "root")
        check("a second mirror changes nothing", not again.all(), str(again))

    print("lean checks")
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        put(t, "lean/AFTD.lean", "import AFTD.Prelude\nimport AFTD.Kb.Tcs.Foo\nimport AFTD.Kb.Tcs.Gone\n"
            "import AFTD.Kb.Tcs.Foo'Bar\n")
        put(t, "lean/AFTD/Prelude.lean")
        put(t, "lean/AFTD/Kb/Tcs/Foo.lean")
        put(t, "lean/AFTD/Kb/Tcs/Foo'Bar.lean")
        put(t, "lean/AFTD/Kb/Tcs/Orphan.lean")
        got = check_lean(t, snap(decl("foo"), decl("bar", lean_path=""),
                                 decl("baz", lean_path="lean/AFTD/Kb/Tcs/Baz.lean")))
        joined = "\n".join(got)
        check("an import with no module is caught", "AFTD.Kb.Tcs.Gone" in joined, joined)
        check("a module lake build would never check is caught",
              "AFTD.Kb.Tcs.Orphan is published but not imported" in joined, joined)
        check("a module whose name has a prime is read whole",
              "Foo'Bar" not in joined and "AFTD.Kb.Tcs.Foo " not in joined, joined)
        check("a declaration without a module is caught", "bar has no Lean module" in joined, joined)
        check("a declaration whose module was not published is caught",
              "baz: lean/AFTD/Kb/Tcs/Baz.lean" in joined, joined)
        check("a declaration with its module passes", not any(p.startswith("foo") for p in got), joined)

    print("message")
    old = snap(decl("a"), decl("b"))
    new = snap(decl("a"), decl("c"), decl("d"))
    m = message(old, new, Changes(added=["lean/AFTD/Kb/Tcs/C.lean", "lean/AFTD/Kb/Tcs/D.lean"]))
    check("new declarations lead the title", m.startswith("Publish 2 new declarations, retire 1\n"),
          m.splitlines()[0])
    check("new declarations are listed under their domain",
          "Theoretical Computer Science:\n- c: about c\n- d: about d" in m, m)
    check("a retired declaration is named", "- b" in m.split("renamed or retired")[-1], m)
    check("new modules are not counted as changed ones", "existing Lean module" not in m, m)
    m = message(new, new, Changes(updated=["web/static/style.css"]))
    check("a site-only change says so", m.startswith("Update the site\n")
          and "- web/static/style.css" in m, m)
    m = message(new, new, Changes(updated=["lean/AFTD/Kb/Tcs/A.lean"]))
    check("a re-proved module is an update to the sources",
          m.startswith("Update Lean sources\n") and "1 existing Lean module changed." in m, m)
    m = message(None, new, Changes())
    check("the first publish counts everything as new", m.startswith("Publish 3 new declarations\n"), m)

    print("publish")
    with tempfile.TemporaryDirectory() as tmp:
        src, target = Path(tmp) / "private", Path(tmp) / "public"
        source_tree(src, ["alpha", "beta"])
        target.mkdir()
        git(target, "init", "-q", "-b", "main")
        git(target, "config", "user.name", "t")
        git(target, "config", "user.email", "t@t")
        put(target, "LICENSE", "public domain")  # added by hand, must survive
        git(target, "add", "-A")
        git(target, "commit", "-q", "-m", "init")
        quiet = lambda *a: None  # noqa: E731
        s1 = snap(decl("alpha"), decl("beta"))

        msg = publish(target, s1, src_root=src, site_checks=False, log=quiet)
        files = set(git(target, "ls-files").split())
        check("the first publish commits", msg is not None and msg.startswith("Publish 2 new"), str(msg))
        check("platform/ lands at the repository root",
              {"README.md", "web/build.py", ".github/workflows/site.yml"} <= files, str(files))
        check("the Lean project lands under lean/",
              {"lean/AFTD.lean", "lean/lakefile.toml", "lean/AFTD/Kb/Tcs/Alpha.lean"} <= files, str(files))
        check("the snapshot is written for the site", "web/data/kb.json.gz" in files, str(files))
        check("scratch, build output, caches and previews stay private",
              not any(("Scratch" in f or ".lake" in f or "__pycache__" in f) for f in files), str(files))
        check("a file added there by hand survives", "LICENSE" in files)

        again = publish(target, s1, src_root=src, site_checks=False, log=quiet)
        check("publishing the same state again commits nothing", again is None, str(again))
        later = snap(decl("alpha"), decl("beta"), generated="2026-09-29T12:00:00Z")
        again = publish(target, later, src_root=src, site_checks=False, log=quiet)
        check("a new snapshot of an unchanged database commits nothing either",
              again is None, str(again))

        # A rename: beta becomes gamma.
        (src / "lean/AFTD/Kb/Tcs/Beta.lean").unlink()
        source_tree(src, ["alpha", "gamma"])
        msg = publish(target, snap(decl("alpha"), decl("gamma"), generated="2026-09-30T00:00:00Z"),
                      src_root=src, site_checks=False, log=quiet)
        files = set(git(target, "ls-files").split())
        check("a rename publishes the new module", "lean/AFTD/Kb/Tcs/Gamma.lean" in files)
        check("and deletes the old one", "lean/AFTD/Kb/Tcs/Beta.lean" not in files, str(files))
        check("and says both", msg is not None and "Publish 1 new declaration, retire 1" in msg, str(msg))

        put(target, "web/build.py", "edited by hand")
        try:
            publish(target, snap(decl("alpha"), decl("gamma")), src_root=src, site_checks=False, log=quiet)
            check("uncommitted edits there are refused", False)
        except PublishError as err:
            check("uncommitted edits there are refused", "uncommitted changes" in str(err), str(err))
        # A publish killed midway (a step's time cap) left its own files there
        # and its mark: the next one goes over them.
        (target / ".git" / "aftd-publish-unfinished").touch()
        said = []
        publish(target, snap(decl("alpha"), decl("gamma")), src_root=src, site_checks=False,
                log=said.append)
        check("what a killed publish left is published over",
              not git(target, "status", "--porcelain")
              and (target / "web/build.py").read_text() != "edited by hand"
              and any("killed midway" in m for m in said), str(said))
        check("and its mark is gone", not (target / ".git" / "aftd-publish-unfinished").exists())
        put(target, "web/build.py", "edited by hand")
        try:
            publish(target, snap(decl("alpha"), decl("gamma")), src_root=src, site_checks=False, log=quiet)
            check("so edits made after it are refused again", False)
        except PublishError as err:
            check("so edits made after it are refused again", "uncommitted changes" in str(err), str(err))
        git(target, "checkout", ".")

        # The agents keep proving while a publish runs: a module written before
        # the root is regenerated to import it waits for the next publish.
        put(src, "lean/AFTD/Kb/Tcs/Orphan.lean", "theorem orphan : True := trivial\n")
        publish(target, snap(decl("alpha"), decl("gamma")), src_root=src, site_checks=False, log=quiet)
        check("a module the root does not import yet is held back",
              not (target / "lean/AFTD/Kb/Tcs/Orphan.lean").exists()
              and not git(target, "status", "--porcelain"))
        said = []
        publish(target, snap(decl("alpha", used_by=["orphan"]), decl("gamma"), decl("orphan"),
                             decl("beyond", deps=["orphan"])),
                src_root=src, site_checks=False, log=said.append)
        kb = json.loads(gzip.decompress((target / "web/data/kb.json.gz").read_bytes()))
        names = [d["name"] for d in kb["declarations"]]
        check("so does its declaration, and what depends on it",
              names == ["alpha", "gamma"] and kb["totals"]["declarations"] == 2, str(names))
        check("and nothing on the site links to it", kb["declarations"][0]["used_by"] == [], str(kb))
        check("the publish says what waits", any("orphan" in m for m in said), str(said))

        head = git(target, "rev-parse", "HEAD")
        try:
            publish(target, snap(decl("alpha"), decl("gamma"), decl("bar", lean_path="")),
                    src_root=src, site_checks=False, log=quiet)
            check("a failed check blocks the commit", False)
        except PublishError as err:
            check("a failed check blocks the commit",
                  "bar has no Lean module" in str(err) and git(target, "rev-parse", "HEAD") == head,
                  str(err))
        check("and leaves the checkout clean, so the next publish is not refused",
              not git(target, "status", "--porcelain"))
        check("the attempt is kept in a stash", "publish failed" in git(target, "stash", "list"))

    print("work pushed from elsewhere")
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        quiet = lambda *a: None  # noqa: E731

        def repo(path: Path) -> Path:
            git(path, "config", "user.name", "t")
            git(path, "config", "user.email", "t@t")
            return path

        # The private repository and the public one, each with a remote.
        for bare in ("private.git", "public.git"):
            git(t, "init", "-q", "--bare", "-b", "main", bare)
        src = t / "private"
        source_tree(src, ["alpha"])
        git(t, "init", "-q", "-b", "main", "private")
        repo(src)
        git(src, "remote", "add", "origin", str(t / "private.git"))
        git(src, "add", "-A")
        git(src, "commit", "-q", "-m", "init")
        git(src, "push", "-q", "origin", "main")
        git(t, "clone", "-q", str(t / "public.git"), "public")
        target = repo(t / "public")
        put(target, "LICENSE", "public domain")
        git(target, "add", "-A")
        git(target, "commit", "-q", "-m", "init")
        git(target, "push", "-q", "origin", "HEAD:main")
        s1 = snap(decl("alpha"))
        publish(target, s1, src_root=src, push=True, site_checks=False, log=quiet)
        last = git(target, "log", "-1", "--format=%B")
        check("a publish commit carries the trailer", "\nPublished-from: " in last, last)

        # A fix made in the public repository directly, from another checkout.
        git(t, "clone", "-q", str(t / "public.git"), "elsewhere")
        other = repo(t / "elsewhere")
        put(other, "web/build.py", "print('fixed there')\n")
        git(other, "commit", "-q", "-am", "Fix the build there")
        git(other, "push", "-q", "origin", "HEAD:main")
        before = git(src, "rev-parse", "HEAD")
        put(src, "platform/README.md", "# public, edited here\n")  # someone's work in progress
        publish(target, s1, src_root=src, push=True, site_checks=False, log=quiet)
        check("the fix survives in the public repository",
              (target / "web/build.py").read_text() == "print('fixed there')\n")
        check("and is carried back into the private one",
              (src / "platform/web/build.py").read_text() == "print('fixed there')\n")
        msg = git(src, "log", "-1", "--format=%B")
        check("committed there under its own message",
              git(src, "rev-parse", "HEAD^").strip() == before.strip()
              and msg.startswith("Fix the build there") and "Back-ported-from: public@" in msg, msg)
        check("without the work in progress next to it",
              "platform/README.md" in git(src, "status", "--porcelain")
              and git(src, "show", "--name-only", "--format=", "HEAD").split()
              == ["platform/web/build.py"])
        check("and pushed", git(src, "rev-parse", "HEAD") == git(src, "rev-parse", "origin/main"))
        check("the public repository's local copy is pushed too",
              git(target, "rev-parse", "HEAD") == git(target, "rev-parse", "origin/main"))
        git(src, "checkout", "platform/README.md")
        head = git(src, "rev-parse", "HEAD")
        publish(target, s1, src_root=src, push=True, site_checks=False, log=quiet)
        publish(target, s1, src_root=src, push=True, site_checks=False, log=quiet)
        check("carried once, not again", git(src, "rev-parse", "HEAD") == head
              and (target / "web/build.py").read_text() == "print('fixed there')\n")

        # A change made both here and there by hand, built on here since: the
        # hand commit's patch no longer applies, but nothing is lost either.
        put(src, "platform/web/news.json", "[\nold\n]\n")
        git(src, "add", "-A")
        git(src, "commit", "-q", "-m", "News")
        publish(target, s1, src_root=src, push=True, site_checks=False, log=quiet)
        put(src, "platform/web/news.json", "[\nweek\nold\n]\n")
        put(src, "platform/web/weekly/w.json", "report\n")
        git(src, "add", "-A")
        git(src, "commit", "-q", "-m", "A report, written here")
        git(other, "pull", "-q", "origin", "main")
        put(other, "web/news.json", "[\nweek\nold\n]\n")
        put(other, "web/weekly/w.json", "report\n")
        git(other, "add", "-A")
        git(other, "commit", "-q", "-m", "The same report, pushed there by hand")
        git(other, "push", "-q", "origin", "HEAD:main")
        put(src, "platform/web/news.json", "[\nday\nweek\nold\n]\n")
        git(src, "commit", "-q", "-am", "The next day")
        head = git(src, "rev-parse", "HEAD")
        publish(target, s1, src_root=src, push=True, site_checks=False, log=quiet)
        check("a hand change made here too is not carried back, and does not stop the publish",
              git(src, "rev-parse", "HEAD") == head
              and (target / "web/news.json").read_text() == "[\nday\nweek\nold\n]\n")

        # A hand fix to a file that changed here too: refused, nothing undone.
        git(other, "pull", "-q", "origin", "main")
        put(other, "web/build.py", "print('theirs')\n")
        git(other, "commit", "-q", "-am", "Another fix there")
        git(other, "push", "-q", "origin", "HEAD:main")
        put(src, "platform/web/build.py", "print('ours')\n")
        git(src, "commit", "-q", "-am", "Our own change")
        try:
            publish(target, s1, src_root=src, push=True, site_checks=False, log=quiet)
            check("a hand fix that does not apply here stops the publish", False)
        except PublishError as err:
            check("a hand fix that does not apply here stops the publish",
                  "Another fix there" in str(err)
                  and (target / "web/build.py").read_text() == "print('theirs')\n", str(err))

    print(f"\n{'ALL PASSED' if not FAILS else str(FAILS) + ' FAILED'}")
    return 1 if FAILS else 0


def test_main():
    """So pytest runs the script too (it has no test functions of its own)."""
    assert main() == 0


if __name__ == "__main__":
    sys.exit(main())
