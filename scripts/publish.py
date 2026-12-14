#!/usr/bin/env python3
"""Publish the knowledgebase and the site to the public repository.

    python3 scripts/publish.py               # sync, check and commit in ../aftd-platform
    python3 scripts/publish.py --push        # ... and push, which deploys the site
    python3 scripts/publish.py --no-commit   # sync and check; leave the diff to review

The public repository (rainwangphy/aftd-platform) is an output of this one,
never edited by hand. One command puts three things there:

    platform/**      -> the repository root: site, issue forms, workflow,
                        README, programme
    lean/            -> lean/: lakefile, toolchain, manifest, AFTD.lean,
                        AFTD/Prelude.lean, AFTD/Tactic/NumBounds.lean,
                        AFTD/Kb/**
    the database     -> web/data/kb.json.gz, a fresh snapshot (scripts/snapshot.py)

A file under a mirrored path that no longer exists here is deleted there: a
renamed declaration must not leave its old module behind to be built and
linked. Anything else in the public repository -- a LICENSE, a CNAME -- is left
alone.

Nothing is committed unless the result would pass the public repository's own
CI: every declaration has its Lean module, every module is imported by
`AFTD.lean` (an unimported module is one `lake build` never checks), every
import resolves, and the repository's tests and site build pass. The commit
message is written from the difference between the old and the new snapshot,
so the public history reads as what each run added.

The public repository is also pushed to from elsewhere, sometimes with a fix
made there directly. Mirroring this repository over it would quietly undo
such a fix, so before syncing, publish brings the checkout up to its remote
and carries every commit made there by hand back into this repository
(`platform/`, `lean/`), committed here with its own message. A commit is made
by hand if it lacks the `Published-from:` trailer every publish commit
carries. A hand commit that does not apply here stops the publish; nothing
is overwritten.
"""

from __future__ import annotations

import argparse
import filecmp
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))

DEFAULT_TARGET = ROOT.parent / "aftd-platform"
SNAPSHOT = "web/data/kb.json.gz"
OLD_SNAPSHOT = "web/data/kb.json"  # before 29 October, uncompressed
# One file per proved theorem: Lean's goals at each tactic (snapshot.write_traces).
TRACES = "web/data/traces"

# The Lean project, as the public repository needs it to `lake build`.
LEAN_FILES = (
    "lakefile.toml",
    "lean-toolchain",
    "lake-manifest.json",
    ".gitignore",
    "AFTD.lean",
    "AFTD/Prelude.lean",
    # Our tactics; `AFTD.lean` and the modules that use them import them.
    "AFTD/Tactic/NumBounds.lean",
)
LEAN_DIRS = ("AFTD/Kb",)

_IGNORED_PARTS = {"__pycache__", ".DS_Store", ".lake"}
_IMPORT = re.compile(r"^import\s+(AFTD\.[\w.']+)", re.M)


def ignored(rel: str) -> bool:
    """Paths that are never mirrored and never deleted: caches, and the
    generated data the public repository writes for itself."""
    parts = rel.split("/")
    return (
        any(p in _IGNORED_PARTS for p in parts)
        or rel.endswith(".pyc")
        or rel.startswith("web/data/")
    )


# ------------------------------------------------------------------ mirror
@dataclass
class Changes:
    added: list[str] = field(default_factory=list)
    updated: list[str] = field(default_factory=list)
    removed: list[str] = field(default_factory=list)

    def __iadd__(self, other: "Changes") -> "Changes":
        self.added += other.added
        self.updated += other.updated
        self.removed += other.removed
        return self

    def all(self) -> list[str]:
        return sorted(self.added + self.updated + self.removed)


def copy_file(src: Path, dst: Path, rel: str) -> Changes:
    ch = Changes()
    if dst.is_file() and filecmp.cmp(src, dst, shallow=False):
        return ch
    (ch.updated if dst.exists() else ch.added).append(rel)
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src, dst)
    return ch


def mirror_dir(src: Path, dst: Path, rel: str, keep=None) -> Changes:
    """Make `dst` hold exactly the files of `src` (those `keep` accepts, if
    given), ignoring caches."""
    ch = Changes()
    want = set()
    for f in sorted(src.rglob("*")):
        r = f"{rel}/{f.relative_to(src).as_posix()}"
        if f.is_file() and not ignored(r) and (keep is None or keep(f)):
            want.add(r)
            ch += copy_file(f, dst / f.relative_to(src), r)
    if dst.is_dir():
        for f in sorted(dst.rglob("*")):
            r = f"{rel}/{f.relative_to(dst).as_posix()}"
            if f.is_file() and not ignored(r) and r not in want:
                f.unlink()
                ch.removed.append(r)
        # Directories a deletion emptied would otherwise linger in the tree.
        for d in sorted((p for p in dst.rglob("*") if p.is_dir()), reverse=True):
            if not any(d.iterdir()):
                d.rmdir()
    return ch


def sync(src_root: Path, target: Path) -> Changes:
    """Mirror `platform/` and the Lean project into the public repository."""
    ch = Changes()
    platform = src_root / "platform"
    for entry in sorted(platform.iterdir()):
        rel = entry.name
        if ignored(rel):
            continue
        if entry.is_dir():
            ch += mirror_dir(entry, target / rel, rel)
        else:
            ch += copy_file(entry, target / rel, rel)
    lean = src_root / "lean"
    for rel in LEAN_FILES:
        if (lean / rel).is_file():
            ch += copy_file(lean / rel, target / "lean" / rel, f"lean/{rel}")
    # Only the modules the root imports: the agents keep proving while this
    # runs, and a module written before the root is regenerated to import it
    # would fail the check below. It is published next time.
    root = lean / "AFTD.lean"
    imported = set(_IMPORT.findall(root.read_text(encoding="utf-8"))) if root.is_file() else None

    def in_root(f: Path) -> bool:
        if imported is None or f.suffix != ".lean":
            return True
        return ".".join(f.relative_to(lean).with_suffix("").parts) in imported

    for rel in LEAN_DIRS:
        ch += mirror_dir(lean / rel, target / "lean" / rel, f"lean/{rel}", keep=in_root)
    return ch


# ------------------------------------------------------------------- checks
def check_lean(target: Path, snap: dict) -> list[str]:
    """What would make the public `lake build` or the site's links wrong."""
    problems = []
    root = target / "lean" / "AFTD.lean"
    if not root.is_file():
        return ["lean/AFTD.lean is missing"]
    imported = set(_IMPORT.findall(root.read_text(encoding="utf-8")))
    for mod in sorted(imported):
        if not (target / "lean" / (mod.replace(".", "/") + ".lean")).is_file():
            problems.append(f"AFTD.lean imports {mod}, which has no module")
    kb = target / "lean" / "AFTD" / "Kb"
    if kb.is_dir():
        for f in sorted(kb.rglob("*.lean")):
            mod = "AFTD." + f.relative_to(target / "lean" / "AFTD").with_suffix("").as_posix().replace("/", ".")
            if mod not in imported:
                problems.append(
                    f"{mod} is published but not imported by AFTD.lean, so "
                    "`lake build` would never check it"
                )
    for d in snap["declarations"]:
        if not d.get("lean_path"):
            problems.append(f"{d['name']} has no Lean module in lean/AFTD/Kb here")
        elif not (target / d["lean_path"]).is_file():
            problems.append(f"{d['name']}: {d['lean_path']} was not published")
    return problems


def defer_late(snap: dict, src_root: Path, target: Path, log=print) -> dict:
    """`snap` without the declarations whose module `sync` held back."""
    decls = snap["declarations"]
    late = {d["name"] for d in decls
            if d.get("lean_path") and not (target / d["lean_path"]).is_file()
            and (src_root / d["lean_path"]).is_file()}
    if not late:
        return snap
    grew = True
    while grew:
        more = {d["name"] for d in decls if d["name"] not in late and late & set(d.get("deps") or ())}
        grew = bool(more)
        late |= more
    kept = [{**d, "used_by": [u for u in d.get("used_by") or () if u not in late]}
            for d in decls if d["name"] not in late]
    totals = dict(snap.get("totals") or {})
    if "declarations" in totals:
        totals["declarations"] = len(kept)
        totals["definitions"] = sum(1 for d in kept if d.get("is_def"))
        totals["theorems"] = len(kept) - totals["definitions"]
    log(f"{len(late)} declaration(s) not yet in lean/AFTD.lean, published next time: "
        + ", ".join(sorted(late)[:5]))
    return {**snap, "declarations": kept, "totals": totals}


def run_site_checks(target: Path) -> list[str]:
    """The public repository's own CI, run here first."""
    problems = []
    t = subprocess.run(
        [sys.executable, "tests/test_web.py"], cwd=target, capture_output=True, text=True
    )
    if t.returncode != 0:
        fails = [ln.strip() for ln in t.stdout.splitlines() if "FAIL" in ln]
        problems.append(
            "tests/test_web.py failed: "
            + ("; ".join(fails) or (t.stderr.strip().splitlines() or ["?"])[-1])
        )
    with tempfile.TemporaryDirectory() as tmp:
        b = subprocess.run(
            [sys.executable, "web/build.py", "--out", str(Path(tmp) / "_site")],
            cwd=target,
            capture_output=True,
            text=True,
        )
        if b.returncode != 0:
            problems.append(
                "web/build.py failed: " + (b.stderr.strip().splitlines() or ["?"])[-1]
            )
    return problems


# ------------------------------------------------------------------ message
def _clip(text: str, n: int) -> str:
    text = " ".join((text or "").split())
    return text if len(text) <= n else text[: n - 1].rsplit(" ", 1)[0] + "…"


def message(old: dict | None, new: dict, changes: Changes) -> str:
    """A commit message that says what this publish added to the record."""
    before = {d["name"] for d in (old or {}).get("declarations", [])}
    added = [d for d in new["declarations"] if d["name"] not in before]
    after = {d["name"] for d in new["declarations"]}
    removed = sorted(before - after)
    data = {SNAPSHOT, OLD_SNAPSHOT, "lean/AFTD.lean"}
    modules = [p for p in changes.all() if p.startswith("lean/AFTD/Kb/")]
    traces = [p for p in changes.all() if p.startswith(TRACES + "/")]
    other = [p for p in changes.all()
             if p not in data and p not in modules and p not in traces]

    s = lambda n: "" if n == 1 else "s"  # noqa: E731
    if added:
        title = f"Publish {len(added)} new declaration{s(len(added))}"
        if removed:
            title += f", retire {len(removed)}"
    elif removed:
        title = f"Retire {len(removed)} declaration{s(len(removed))}"
    elif other:
        title = "Update the site"
    elif modules:
        title = "Update Lean sources"
    else:
        title = "Refresh the snapshot"

    t = new["totals"]
    body = [
        f"{t['declarations']} declarations in the knowledgebase "
        f"({t['theorems']} theorems, {t['definitions']} definitions), "
        f"snapshot {new['generated']}."
    ]
    if added:
        titles = {d["name"]: d["title"] for d in new.get("domains", [])}
        body.append("")
        by_dom: dict[str, list[dict]] = {}
        for d in added:
            by_dom.setdefault(d["domain"], []).append(d)
        for dom, ds in by_dom.items():
            body.append(f"{titles.get(dom, dom or 'Other')}:")
            body += [f"- {d['name']}: {_clip(d['informal'], 80)}".rstrip(": ") for d in ds]
    if removed:
        body += ["", "No longer in the knowledgebase (renamed or retired):"]
        body += [f"- {n}" for n in removed]
    changed_modules = len(modules) - sum(
        1 for d in added if d.get("lean_path") in modules
    )
    if changed_modules > 0:
        body += ["", f"{changed_modules} existing Lean module{s(changed_modules)} changed."]
    if traces:
        body += ["", f"{len(traces)} proof trace{s(len(traces))} added, updated or removed."]
    if other:
        body += ["", "Site and repository files:"]
        body += [f"- {p}" for p in other[:20]]
        if len(other) > 20:
            body.append(f"- … and {len(other) - 20} more")
    return title + "\n\n" + "\n".join(body) + "\n"


# --------------------------------------------------------------------- git
def git(target: Path, *args: str, input: str | None = None) -> str:
    r = subprocess.run(
        ["git", *args], cwd=target, capture_output=True, text=True, input=input
    )
    if r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)}: {r.stderr.strip()}")
    return r.stdout


def has_head(target: Path) -> bool:
    return subprocess.run(
        ["git", "rev-parse", "--verify", "-q", "HEAD"], cwd=target, capture_output=True
    ).returncode == 0


def staged(target: Path) -> Changes:
    """What the commit would contain, against HEAD (or nothing, before the first)."""
    ch = Changes()
    for line in git(target, "diff", "--cached", "--name-status", "--no-renames").splitlines():
        status, _, path = line.partition("\t")
        {"A": ch.added, "D": ch.removed}.get(status[:1], ch.updated).append(path)
    return ch


class PublishError(Exception):
    pass


TRAILER = "Published-from"
# In the public checkout's .git while a publish has files of its own lying in
# the working tree. One killed there (the explain step's time cap, 4 December)
# leaves both, and the next publish goes over what it left instead of refusing.
UNFINISHED = "aftd-publish-unfinished"


def _ok(cwd: Path, *args: str, input: str | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True,
                          input=input)


def upstream_of(target: Path) -> str | None:
    """`origin/<branch>`, fetched, or None without a remote to follow."""
    if "origin" not in git(target, "remote").split():
        return None
    branch = git(target, "rev-parse", "--abbrev-ref", "HEAD").strip()
    if _ok(target, "fetch", "-q", "origin", branch).returncode != 0:
        print(f"warning: could not fetch {target}'s origin", file=sys.stderr)
    ref = f"origin/{branch}"
    return ref if _ok(target, "rev-parse", "--verify", "-q", ref).returncode == 0 else None


def catch_up(target: Path, upstream: str | None, log=print) -> list[str]:
    """Bring the checkout up to `upstream`; return the commits since the last
    publish that publish did not make, oldest first."""
    if not has_head(target):
        return []
    before = git(target, "rev-parse", "HEAD").strip()
    if upstream:
        behind = int(git(target, "rev-list", "--count", f"HEAD..{upstream}"))
        ahead = int(git(target, "rev-list", "--count", f"{upstream}..HEAD"))
        if behind:
            how = ("rebase", "-q", upstream) if ahead else ("merge", "-q", "--ff-only", upstream)
            r = _ok(target, *how)
            if r.returncode != 0:
                if ahead:
                    _ok(target, "rebase", "--abort")
                raise PublishError(
                    f"{target} cannot be brought up to {upstream}: "
                    f"{(r.stderr or r.stdout).strip()}"
                )
            log(f"caught up with {behind} commit(s) pushed to {upstream} from elsewhere")
    last = git(target, "log", "-1", "--format=%H", f"--grep=^{TRAILER}:",
               upstream or "HEAD").strip()
    if not last and upstream:
        # Before the first commit with a trailer: whatever this checkout had.
        last = git(target, "merge-base", before, upstream).strip()
    if not last:
        return []
    return [
        c for c in git(target, "rev-list", "--reverse", "--no-merges", f"{last}..HEAD").split()
        if f"\n{TRAILER}:" not in "\n" + git(target, "log", "-1", "--format=%B", c)
    ]


def source_path(rel: str, src_root: Path) -> str | None:
    """Where a file of the public repository comes from here, if it is mirrored."""
    if ignored(rel):
        return None
    if rel.startswith("lean/"):
        sub = rel[len("lean/"):]
        mirrored = sub in LEAN_FILES or any(sub.startswith(d + "/") for d in LEAN_DIRS)
        return rel if mirrored else None
    return f"platform/{rel}" if (src_root / "platform" / rel.split("/")[0]).exists() else None


def _made_here_too(target: Path, c: str, mapped: dict[str, str], repo: Path) -> bool:
    """Whether every file hand commit `c` touched once held, in `repo`'s history,
    exactly what the commit left it holding: the same change was made here as
    well, perhaps built on since, so carrying it back would undo nothing and its
    patch need not apply to the file as it is now (a news list that has grown
    since, say). A file the commit deleted is left to the patch check."""
    for f, here in mapped.items():
        r = _ok(target, "rev-parse", "-q", "--verify", f"{c}:{f}")
        if r.returncode != 0:
            return False
        h = _ok(repo, "log", "--format=", "--raw", "--no-abbrev", "--no-renames",
                "HEAD", "--", here)
        if h.returncode != 0 or r.stdout.strip() not in h.stdout.split():
            return False
    return True


def backport(target: Path, commits: list[str], dests: list[Path], repo: Path | None,
             git_lock: str = "", log=print) -> list[str]:
    """Apply each hand commit to every tree in `dests`, and commit it in `repo`
    (one of them, or None). Returns the commits made in `repo`."""
    made = []
    for c in commits:
        subject = git(target, "log", "-1", "--format=%h %s", c).strip()
        files = git(target, "diff-tree", "--no-commit-id", "--name-only", "-r",
                    "--no-renames", c).split()
        mapped = {f: source_path(f, dests[0]) for f in files}
        mapped = {f: s for f, s in mapped.items() if s}
        if not mapped:
            continue
        if repo is not None and _made_here_too(target, c, mapped, repo):
            log(f"{target.name} commit {subject} was made here too; nothing to carry back")
            continue
        # `git show` names the files as the public repository does; `platform/`
        # files take the prefix here, `lean/` ones keep their path.
        patches = []
        for group, prefix in (([f for f, s in mapped.items() if s != f], "platform"),
                              ([f for f, s in mapped.items() if s == f], "")):
            if group:
                patch = git(target, "show", "--format=", "--binary", "--no-renames",
                            c, "--", *group)
                patches.append((patch, ["--directory=" + prefix] if prefix else []))
        for dest in dests:
            todo = []
            for patch, opts in patches:
                if _ok(dest, "apply", "-R", "--check", *opts, input=patch).returncode == 0:
                    continue  # already here
                r = _ok(dest, "apply", "--check", *opts, input=patch)
                if r.returncode != 0:
                    raise PublishError(
                        f"{target.name} commit {subject} was made there directly and "
                        f"does not apply to {dest}:\n  {r.stderr.strip()}\nPublishing "
                        "would undo it. Carry it over by hand, then publish again."
                    )
                todo.append((patch, opts))
            if not todo:
                continue
            here = sorted(mapped.values())
            if dest == repo and git(repo, "status", "--porcelain", "--", *here).strip():
                raise PublishError(
                    f"{target.name} commit {subject} was made there directly and changes "
                    f"files with uncommitted edits here ({', '.join(here)}). Publishing "
                    "would undo it. Carry it over by hand, then publish again."
                )
            for patch, opts in todo:
                git(dest, "apply", *opts, input=patch)
            if dest != repo:
                continue
            msg = git(target, "log", "-1", "--format=%B", c)
            msg = git(repo, "interpret-trailers", "--trailer",
                      f"Back-ported-from: {target.name}@{c[:12]}", input=msg)
            lock = None
            if git_lock:
                from aftd.daily import DirLock

                lock = DirLock(git_lock, "git lock", 1800, log)
                if not lock.acquire():
                    raise PublishError(f"git lock busy; {subject} applied to {repo} "
                                       "but not committed")
            try:
                git(repo, "add", "--", *here)
                git(repo, "commit", "-q", "-F", "-", "--", *here, input=msg)
            finally:
                if lock:
                    lock.release()
            made.append(c)
            log(f"carried {subject} over from {target.name} into {repo.name}")
    return made


def _git_toplevel(path: Path) -> Path | None:
    r = _ok(path, "rev-parse", "--show-toplevel")
    return Path(r.stdout.strip()).resolve() if r.returncode == 0 else None


def publish(
    target: Path,
    snap: dict,
    *,
    src_root: Path = ROOT,
    source_repo: Path | None | str = "src_root",
    commit: bool = True,
    push: bool = False,
    force: bool = False,
    site_checks: bool = True,
    git_lock: str = "",
    log=print,
    traces: dict | None = None,
) -> str | None:
    """Catch up, carry hand commits back, sync, check and commit (and push).
    Returns the commit message, or None when the public repository already
    matched.

    `source_repo` is the repository a hand commit made in the public one is
    committed back into: by default `src_root` when that is a repository's
    root. Publishing from an export of HEAD, pass the repository itself, or
    the next publish from the working tree would undo the hand commit.

    `traces` (name -> trace, from `snapshot(..., traces=)`) replaces the
    proof traces there; None leaves them as they are."""
    if not (target / ".git").exists():
        raise PublishError(f"{target} is not a git repository")
    if git(target, "status", "--porcelain").strip() and not force:
        if not (target / ".git" / UNFINISHED).exists():
            raise PublishError(
                f"{target} has uncommitted changes. publish writes there itself; "
                "commit or discard them first, or pass --force to overwrite."
            )
        log(f"{target} holds what a publish killed midway left; publishing over it")
    if source_repo == "src_root":
        top = _git_toplevel(src_root)
        source_repo = src_root if top == src_root.resolve() else None
    dests = list(dict.fromkeys(p for p in (src_root, source_repo) if p is not None))
    stamp = git(source_repo or ROOT, "rev-parse", "--short=12", "HEAD").strip() \
        if _git_toplevel(source_repo or ROOT) else "unknown"

    for attempt in range(1, 4):
        upstream = upstream_of(target)
        hand = catch_up(target, upstream, log)
        if hand and backport(target, hand, dests, source_repo, git_lock, log) and push:
            from aftd import gitsync

            if not gitsync.push(source_repo, log):
                log(f"warning: the carried-over commits are committed in {source_repo} "
                    "but not pushed")
        msg = _sync_and_commit(target, snap, src_root, commit, site_checks, stamp, log,
                               traces)
        if not (commit and push) or not upstream:
            if commit and not push and msg is not None:
                log(f"to release it:  git -C {target} push")
            return msg
        if not int(git(target, "rev-list", "--count", f"{upstream}..HEAD")):
            return msg
        if _ok(target, "push", "-q", "origin", "HEAD").returncode == 0:
            log("pushed; the site workflow deploys it in a few minutes")
            return msg
        if attempt == 3:
            raise PublishError(f"push from {target} rejected three times; committed, not pushed")
        # Someone pushed meanwhile. Our commit is regenerated on top of theirs,
        # so their commit is seen (and carried back, if made by hand) first.
        log("push rejected: the public repository moved on; publishing again on top")
        if _ok(target, "reset", "-q", "--keep", upstream).returncode != 0:
            raise PublishError(f"push rejected and {target} cannot be reset to {upstream}")
    return None


def _sync_and_commit(target: Path, snap: dict, src_root: Path, commit: bool,
                     site_checks: bool, stamp: str, log,
                     traces: dict | None = None) -> str | None:
    # "Before" is what was last committed there, not whatever is lying in the
    # working tree: the message describes the commit, and with --force the
    # working tree may hold edits nobody made through here.
    from snapshot import read, write, write_traces  # the one format, so it never forks

    old = None
    if has_head(target):
        for path in (SNAPSHOT, OLD_SNAPSHOT):
            r = subprocess.run(["git", "show", f"HEAD:{path}"], cwd=target, capture_output=True)
            if r.returncode == 0:
                old = read(r.stdout)
                break
    # A snapshot is stamped when it is taken, so one taken from an unchanged
    # database differs from the last only by its stamp. Keep the old stamp
    # then, or every publish would commit a new timestamp and nothing else.
    if old is not None and {**old, "generated": ""} == {**snap, "generated": ""}:
        snap = {**snap, "generated": old["generated"]}
    unfinished = target / ".git" / UNFINISHED
    if unfinished.parent.is_dir():
        unfinished.touch()
    sync(src_root, target)
    # Declarations proved after the root was last regenerated: their modules
    # were held back by sync, so they wait for the next publish, and so does
    # anything that depends on them.
    snap = defer_late(snap, src_root, target, log)
    write(snap, target / SNAPSHOT)
    (target / OLD_SNAPSHOT).unlink(missing_ok=True)
    if traces is not None:
        write_traces(traces, target / TRACES)

    problems = check_lean(target, snap)
    if site_checks and not problems:
        problems += run_site_checks(target)
    if problems:
        # Not left in the working tree, where they would block every later
        # publish ("uncommitted changes"): stashed, to inspect if need be.
        _ok(target, "stash", "push", "-q", "--include-untracked", "-m", f"publish failed {stamp}")
        unfinished.unlink(missing_ok=True)
        raise PublishError(
            "not committed -- the public CI would fail on this:\n  "
            + "\n  ".join(problems)
            + f"\nThe attempt is stashed in {target}: `git -C {target} stash show -p --include-untracked`"
            " shows it, `git stash drop` discards it."
        )

    git(target, "add", "-A")
    changes = staged(target)
    # From here the working tree is clean or what is in it is meant to be
    # there (--no-commit leaves its diff to review).
    if not commit or not changes.all():
        unfinished.unlink(missing_ok=True)
    if not changes.all():
        log(f"nothing new to publish: {target} already matches")
        return None
    msg = message(old, snap, changes)
    if not commit:
        log(msg)
        log(f"(--no-commit: changes left staged in {target})")
        return msg
    msg = msg.rstrip() + f"\n\n{TRAILER}: {stamp}\n"
    git(target, "commit", "-q", "-F", "-", input=msg)
    unfinished.unlink(missing_ok=True)
    log(msg.rstrip())
    log(f"\ncommitted in {target}: {git(target, 'log', '--oneline', '-1').strip()}")
    return msg


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--to", default=str(DEFAULT_TARGET), help="public repository checkout")
    ap.add_argument("--push", action="store_true", help="push after committing")
    ap.add_argument("--no-commit", action="store_true", help="sync and check only")
    ap.add_argument(
        "--force", action="store_true", help="publish over uncommitted changes there"
    )
    ap.add_argument("--config", default=None)
    ap.add_argument("--funding", default=str(ROOT / "funding.json"))
    args = ap.parse_args()

    from aftd.config import Config
    from aftd.daily import PUBLISH_RECORDED_ENV, record_hand_publish
    from snapshot import snapshot

    target = Path(args.to).resolve()
    site = json.loads((ROOT / "platform" / "web" / "site.json").read_text())
    try:
        url = git(target, "remote", "get-url", "origin").strip()
        if site["repo"] not in url:
            print(
                f"warning: {target} pushes to {url}, but the site links to "
                f"{site['repo']} (platform/web/site.json)",
                file=sys.stderr,
            )
    except RuntimeError:
        pass
    cfg = Config.load(args.config)
    # A real push not run by the day's release records its outcome where the
    # release's is kept (logs/daily.log, the inbox): see record_hand_publish.
    record = (args.push and not args.no_commit
              and not os.environ.get(PUBLISH_RECORDED_ENV))
    traces: dict[str, dict] = {}
    snap = snapshot(cfg, Path(args.funding), traces=traces)
    try:
        publish(
            target,
            snap,
            traces=traces,
            commit=not args.no_commit,
            push=args.push and not args.no_commit,
            force=args.force,
            git_lock=cfg.git_lock_dir,
        )
    except PublishError as err:
        print(f"publish: {err}", file=sys.stderr)
        if record:
            record_hand_publish(cfg, False, f"publish: {err}")
        return 1
    except Exception as err:  # a git failure, say: still recorded as failed
        if record:
            record_hand_publish(cfg, False, f"publish failed: {type(err).__name__}: {err}")
        raise
    if record:
        record_hand_publish(cfg, True, "")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
