"""Pushing to a remote that may have moved on.

The user also pushes from elsewhere, so the branch here can be behind its
remote when the daily run pushes. The working tree is shared by several
sessions and is never clean, which rules out `git pull --rebase`; a merge is
used instead. Git performs it with a dirty tree as long as the incoming
changes do not touch a file someone here has edited, and refuses (changing
nothing) otherwise. Nothing staged by another session can end up in the merge
commit either: git refuses to merge over a dirty index.

Two files are rewritten by machines on both sides and conflict for no real
reason; they are merged here by content:

    lean/AFTD.lean          the root import file: a three-way merge of the
                            import set, written as `regenerate_root` writes it
    platform/web/news.json  the News entries: a three-way merge of the list

Any other conflict aborts the merge: the commits stay local, nothing is lost,
and the log names the files that need a hand.

    python -m aftd.gitsync            # merge origin/<branch> into HEAD
    python -m aftd.gitsync --push     # ... and push
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from pathlib import Path
from typing import Callable

Log = Callable[[str], None]


def _git(repo: Path, *args: str, input: str | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True,
                          text=True, input=input)


def _out(repo: Path, *args: str) -> str:
    r = _git(repo, *args)
    if r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)}: {r.stderr.strip()}")
    return r.stdout.strip()


def _stage(repo: Path, n: int, path: str) -> str | None:
    """One side of a conflicted file (1 base, 2 ours, 3 theirs); None if absent."""
    r = _git(repo, "show", f":{n}:{path}")
    return r.stdout if r.returncode == 0 else None


# ------------------------------------------------------------- resolvers
_SECTION = re.compile(r"^--\s+(\S+)\s*$")
_IMPORT = re.compile(r"^import\s+(\S+)\s*$")


def _imports(text: str | None) -> tuple[list[str], set[tuple[str, str]]]:
    """The header imports (before any section) and the (domain, module) pairs."""
    head, pairs, domain = [], set(), None
    for line in (text or "").splitlines():
        if m := _SECTION.match(line):
            domain = m.group(1)
        elif m := _IMPORT.match(line):
            if domain is None:
                head.append(m.group(1))
            else:
                pairs.add((domain, m.group(1)))
    return head, pairs


def merge_imports(base: str | None, ours: str | None, theirs: str | None) -> str:
    """Three-way merge of `lean/AFTD.lean`: an import either side added is
    kept, one either side removed is dropped."""
    (bh, b), (oh, o), (th, t) = _imports(base), _imports(ours), _imports(theirs)
    keep = (o & t) | (o - b) | (t - b)
    head = list(dict.fromkeys(oh + [m for m in th if m not in bh]))
    by_domain: dict[str, set[str]] = {}
    for d, m in keep:
        by_domain.setdefault(d, set()).add(m)
    lines = [f"import {m}" for m in head]
    for d in sorted(by_domain, key=lambda d: (d == "unclassified", d)):
        lines += ["", f"-- {d}"] + [f"import {m}" for m in sorted(by_domain[d])]
    return "\n".join(lines) + "\n"


def _slot(e: dict) -> tuple | None:
    """Entries of which there is one per period: a rerun replaces, not adds."""
    k = e.get("kind")
    if k == "daily":
        return (k, e.get("date"))
    if k in ("weekly", "monthly"):
        return (k, e.get("week") or e.get("month") or e.get("date"))
    return None


def merge_news(base: str | None, ours: str | None, theirs: str | None) -> str:
    """Three-way merge of `platform/web/news.json`, entry by entry, in our
    order; an entry only they added goes before the entry it preceded there."""
    B, O, T = (json.loads(x) if x else {"entries": []} for x in (base, ours, theirs))
    key = lambda e: json.dumps(e, sort_keys=True, ensure_ascii=False)  # noqa: E731
    bk = {key(e) for e in B["entries"]}
    ok = {key(e) for e in O["entries"]}
    tk = {key(e) for e in T["entries"]}
    removed = (bk - ok) | (bk - tk)
    result = [e for e in O["entries"] if key(e) not in removed]
    have = {key(e) for e in result}
    slots = {_slot(e) for e in result} - {None}
    for i, e in enumerate(T["entries"]):
        k = key(e)
        if k in have or k in removed or (_slot(e) is not None and _slot(e) in slots):
            continue
        nxt = next((key(f) for f in T["entries"][i + 1:] if key(f) in have), None)
        pos = next((j for j, f in enumerate(result) if key(f) == nxt), len(result))
        result.insert(pos, e)
        have.add(k)
    merged = {k: (T.get(k) if O.get(k) == B.get(k) else O.get(k))
              for k in dict.fromkeys([*O, *T]) if k != "entries"}
    merged["entries"] = result
    return json.dumps(merged, ensure_ascii=False, indent=1) + "\n"


RESOLVERS: dict[str, Callable[[str | None, str | None, str | None], str]] = {
    "lean/AFTD.lean": merge_imports,
    "platform/web/news.json": merge_news,
}


# ------------------------------------------------------------------ merge
def branch_of(repo: Path) -> str:
    return _out(repo, "rev-parse", "--abbrev-ref", "HEAD")


def catch_up(repo: Path, log: Log = print, remote: str = "origin",
             branch: str | None = None) -> bool:
    """Merge `remote/branch` into HEAD. True when HEAD now contains it."""
    branch = branch or branch_of(repo)
    if remote not in _out(repo, "remote").split():
        return True
    r = _git(repo, "fetch", "-q", remote, branch)
    if r.returncode != 0:
        log(f"gitsync: fetch from {remote} failed: {r.stderr.strip()}")
        return False
    upstream = f"{remote}/{branch}"
    behind = int(_out(repo, "rev-list", "--count", f"HEAD..{upstream}"))
    if not behind:
        return True
    msg = f"Merge {upstream}: work pushed from elsewhere"
    r = _git(repo, "merge", "-q", "--no-edit", "-m", msg, upstream)
    if r.returncode == 0:
        log(f"gitsync: merged {behind} commit(s) from {upstream}")
        return True
    unmerged = _out(repo, "diff", "--name-only", "--diff-filter=U").split()
    if not unmerged:
        # Refused before touching anything, e.g. an incoming change to a file
        # another session has uncommitted edits in.
        log(f"gitsync: cannot merge {upstream} yet: {(r.stderr or r.stdout).strip()}")
        return False
    unresolved = [f for f in unmerged if f not in RESOLVERS]
    if not unresolved:
        try:
            for f in unmerged:
                text = RESOLVERS[f](*(_stage(repo, n, f) for n in (1, 2, 3)))
                (repo / f).write_text(text, encoding="utf-8")
                _out(repo, "add", "--", f)
            _out(repo, "commit", "-q", "--no-edit")
            log(f"gitsync: merged {behind} commit(s) from {upstream}, "
                f"combining {', '.join(unmerged)}")
            return True
        except Exception as e:  # a resolver choked: leave it to a person
            log(f"gitsync: could not combine {', '.join(unmerged)}: {e}")
            unresolved = unmerged
    _git(repo, "merge", "--abort")
    log(f"gitsync: merging {upstream} conflicts in {', '.join(unresolved)}; "
        "merge left undone, local commits not pushed. Resolve by hand: "
        f"git -C {repo} merge {upstream}")
    return False


def push(repo: Path, log: Log = print, remote: str = "origin", tries: int = 3) -> bool:
    """Catch up with the remote, then push; again if someone pushed meanwhile."""
    branch = branch_of(repo)
    for _ in range(tries):
        if not catch_up(repo, log, remote, branch):
            return False
        r = _git(repo, "push", "-q", remote, f"HEAD:{branch}")
        if r.returncode == 0:
            return True
        log(f"gitsync: push rejected ({r.stderr.strip().splitlines()[-1:]}); trying again")
    log(f"gitsync: gave up pushing {branch} after {tries} tries")
    return False


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", default=str(Path(__file__).resolve().parent.parent))
    ap.add_argument("--push", action="store_true", help="push after merging")
    args = ap.parse_args()
    repo = Path(args.repo)
    ok = push(repo) if args.push else catch_up(repo)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
