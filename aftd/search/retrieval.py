"""Retrieval over the Mathlib source tree and over the knowledge base itself.

The prover's most common failure mode is inventing a lemma name that does not
exist. These tools let it confirm what is really there before writing a tactic.

Search runs in-process with Python's `re` rather than shelling out to grep: a
full scan of Mathlib (8.3k files, ~100 MB) takes about 0.3s with a substring
prefilter, and it gives the agents real regex semantics on every platform.
"""

from __future__ import annotations

import fnmatch
import re
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from ..kb import Store
from ..lean import LeanEnv

_DECL_KINDS = "theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque"
# A cheap literal to prefilter files with, pulled out of the regex.
_LITERAL = re.compile(r"[A-Za-z_][A-Za-z0-9_]{2,}")


@dataclass
class Hit:
    file: str
    line: int
    text: str

    def format(self) -> str:
        return f"{self.file}:{self.line}: {self.text.strip()[:300]}"


@lru_cache(maxsize=8)
def _file_list(root: str, suffixes: tuple[str, ...] = (".lean",)) -> tuple[Path, ...]:
    base = Path(root)
    return tuple(
        sorted(p for p in base.rglob("*") if p.is_file() and p.suffix in suffixes)
    )


def _prefilter(pattern: str) -> str | None:
    """A plain substring every match must contain, or None."""
    stripped = re.sub(r"\(\?:[^)]*\)|\[[^\]]*\]|\\[a-zA-Z]|[.*+?^$(){}|]", " ", pattern)
    words = _LITERAL.findall(stripped)
    return max(words, key=len) if words else None


def scan(
    root: Path,
    pattern: str,
    *,
    max_results: int,
    path_glob: str | None = None,
    flags: int = re.MULTILINE,
    suffixes: tuple[str, ...] = (".lean",),
    prefix: str = "Mathlib/",
    one_hit_per_line: bool = False,
) -> list[Hit]:
    """Regex-scan a source tree. Shared by the Mathlib index and the paper corpus.

    `one_hit_per_line` matters for prose, where a "line" is a whole paragraph and
    several matches inside it would otherwise be reported as several hits with
    identical text.
    """
    if not root.exists():
        return []
    try:
        rx = re.compile(pattern, flags)
    except re.error as e:
        raise ValueError(f"bad regular expression: {e}") from e
    lit = _prefilter(pattern)
    if lit and flags & re.IGNORECASE:
        lit = lit.lower()
    hits: list[Hit] = []
    seen: set[tuple[str, int]] = set()
    for path in _file_list(str(root), suffixes):
        if path_glob:
            rel = str(path.relative_to(root))
            if not (
                fnmatch.fnmatch(rel, path_glob)
                or fnmatch.fnmatch(path.name, path_glob)
                or fnmatch.fnmatch(rel, f"*{path_glob.strip('*')}*")
            ):
                continue
        try:
            text = path.read_text(errors="replace")
        except OSError:
            continue
        # The prefilter is an optimisation and must not change what matches: a
        # case-insensitive scan needs a case-insensitive prefilter, or a query
        # like `PUMPING` silently finds nothing.
        if lit and lit not in (text.lower() if flags & re.IGNORECASE else text):
            continue
        for m in rx.finditer(text):
            # Report the line the match *ends* on: a declaration regex that also
            # swallows a preceding `@[simp]` line should point at the declaration.
            anchor = max(m.start(), m.end() - 1)
            line = text.count("\n", 0, anchor) + 1
            if one_hit_per_line:
                key = (str(path), line)
                if key in seen:
                    continue
                seen.add(key)
            start = text.rfind("\n", 0, anchor) + 1
            end = text.find("\n", anchor)
            hits.append(
                Hit(
                    f"{prefix}{path.relative_to(root)}",
                    line,
                    text[start : end if end != -1 else len(text)],
                )
            )
            if len(hits) >= max_results:
                return hits
    return hits


class Retrieval:
    def __init__(self, env: LeanEnv, store: Store):
        self.env = env
        self.store = store

    @property
    def _root(self) -> Path:
        return self.env.mathlib_src

    # -------------------------------------------------------------- Mathlib
    def mathlib_grep(
        self, pattern: str, *, path_glob: str | None = None, max_results: int = 30
    ) -> str:
        try:
            hits = scan(
                self._root, pattern, max_results=max_results, path_glob=path_glob
            )
        except ValueError as e:
            return str(e)
        if not hits:
            return f"No match for /{pattern}/ in Mathlib" + (
                f" (paths matching {path_glob})" if path_glob else ""
            )
        return "\n".join(h.format() for h in hits)

    def mathlib_find_decl(self, name_fragment: str, *, max_results: int = 40) -> str:
        frag = re.escape(name_fragment)
        pat = (
            rf"^[ \t]*(?:@\[[^\]]*\][ \t]*\n?[ \t]*)?"
            rf"(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
            rf"(?:{_DECL_KINDS})\s+[A-Za-z0-9_.']*{frag}[A-Za-z0-9_.']*"
        )
        hits = scan(self._root, pat, max_results=max_results)
        if not hits:
            return (
                f"No Mathlib declaration whose name contains '{name_fragment}'. "
                f"Do NOT use a name you have not confirmed exists -- try "
                f"mathlib_grep for the concept, or `example ... := by exact?` "
                f"through lean_check."
            )
        return "\n".join(h.format() for h in hits)

    def mathlib_ls(self, subdir: str = "") -> str:
        root = self._root.resolve()
        base = (self._root / subdir).resolve()
        try:
            base.relative_to(root)
        except ValueError:
            return "Refused: path escapes the Mathlib source tree."
        if not base.is_dir():
            return f"Not a directory: {subdir}"
        entries = sorted(base.iterdir(), key=lambda p: (p.is_file(), p.name))
        return "\n".join(
            f"{'  ' if p.is_file() else 'd '}Mathlib/" f"{p.relative_to(root)}"
            for p in entries
        )

    def mathlib_file(self, rel_path: str, start: int = 1, count: int = 120) -> str:
        rel = (
            rel_path[len("Mathlib/") :] if rel_path.startswith("Mathlib/") else rel_path
        )
        p = (self._root / rel).resolve()
        try:
            p.relative_to(self._root.resolve())
        except ValueError:
            return "Refused: path escapes the Mathlib source tree."
        if not p.is_file():
            return f"No such file: {rel_path}"
        lines = p.read_text(errors="replace").splitlines()
        start = max(1, start)
        chunk = lines[start - 1 : start - 1 + max(1, min(count, 400))]
        if not chunk:
            return f"{rel_path} has {len(lines)} lines; nothing at line {start}."
        body = "\n".join(f"{start + i:5d}| {l}" for i, l in enumerate(chunk))
        return f"{rel_path} (lines {start}-{start + len(chunk) - 1} of {len(lines)})\n{body}"

    # ------------------------------------------------------------------- KB
    def kb_search(
        self, query: str, *, max_results: int = 25, include_failed: bool = False
    ) -> str:
        nodes = self.store.search(query, limit=max_results, include_failed=include_failed)
        if not nodes:
            return f"No knowledge-base node matches '{query}'."
        out = []
        for n in nodes:
            out.append(
                f"- {n.name}  [{n.status}, {n.topic}, kind={n.kind}]\n"
                f"    {n.informal.strip()[:200]}\n"
                f"    {n.statement.strip()[:400]}"
                + (f"\n    retired because: {n.last_error.strip()[:300]}"
                   if n.status == "rejected" else "")
            )
        return "\n".join(out)

    def kb_show(self, name: str, *, with_proof: bool = False) -> str:
        n = self.store.by_name(name)
        if not n:
            return f"No knowledge-base node named '{name}'."
        deps = self.store.direct_deps(n.id)
        users = self.store.dependents(n.id)
        parts = [
            f"name: {n.name}",
            f"status: {n.status}",
            f"topic: {n.topic}",
            f"kind: {n.kind}",
            f"depth: {n.depth}",
            f"attempts: {n.attempts}",
            f"informal: {n.informal}",
            f"depends on: {', '.join(d.name for d in deps) or '(none)'}",
            f"used by: {', '.join(d.name for d in users) or '(none)'}",
            "statement:",
            n.statement.strip(),
        ]
        if with_proof and n.proof:
            parts += ["proof:", n.proof.strip()]
        if n.axioms:
            parts.append(f"axioms: {n.axioms}")
        if n.last_error:
            parts += ["last error:", n.last_error[:1500]]
        return "\n".join(parts)

    def kb_index(
        self, topic: str | None = None, status: str = "proved", limit: int = 200
    ) -> str:
        nodes = self.store.nodes(status=status, topic=topic, limit=limit)
        if not nodes:
            return "(empty)"
        by_topic: dict[str, list] = {}
        for n in nodes:
            by_topic.setdefault(n.topic, []).append(n)
        out = []
        for t in sorted(by_topic):
            out.append(f"## {t}")
            for n in by_topic[t]:
                out.append(f"  {n.name} : {n.informal.strip()[:140]}")
        return "\n".join(out)
