"""Lean proofs written by someone else: where each line came from, and whether
we can afford to compile it.

An import cites one or more files of another project at a fixed commit -- the
repository URL, the full 40-hex commit, the paths -- and gives the Lean as it
goes into the knowledge base: statement, proof, helpers, the same fields
`aftd add` takes. It is compiled here, against our Lean and Mathlib, through
the same gates as anything else (REPL, `#print axioms`, offline `lake build`).
Their build is never trusted, and their project is never built.

What the operator says about the source is not taken on trust either. Code
finds every declaration we compile in the cited files, by name, and compares
the two with comments and whitespace ignored, so the record says which are
*verbatim*, which were *adapted* (the diff is kept, for the reader), and which
were *added here*. Authors come from the file's copyright header, the license
from the repository's LICENSE at that commit; the published module keeps both.

The cited files are data. Elaborating Lean can run code (`#eval`, `run_cmd`,
`initialize`, a custom `elab`), so an import that defines or runs any
metaprogram is refused before Lean sees it, as is anything over the compute
budget: more lines than `import_max_lines`, or a `set_option maxHeartbeats`
above `import_max_heartbeats` (0, unlimited, is always refused).
"""

from __future__ import annotations

import difflib
import re
import subprocess
import urllib.error
import urllib.request
from dataclasses import dataclass, field
from pathlib import Path

from ..lean.source import DEFINITION_KINDS, _code_mask, _strip_comments

COMMIT = re.compile(r"[0-9a-f]{40}\Z")
_GITHUB = re.compile(r"https?://github\.com/([\w.-]+)/([\w.-]+?)(?:\.git)?/?\Z")

# Licenses that let the module be republished in the public repository, as
# long as the copyright notice goes with it. Anything else needs a reason.
PERMISSIVE = ("Apache-2.0", "MIT", "BSD-2-Clause", "BSD-3-Clause", "ISC",
              "CC0-1.0", "Unlicense", "CC-BY-4.0")
LICENSE_FILES = ("LICENSE", "LICENSE.md", "LICENSE.txt", "LICENCE", "COPYING")

# Elaborating these runs code, or defines syntax whose elaboration runs code.
UNSAFE = [
    (re.compile(r"^\s*#(eval|exit|print\s+prefix|run)\b", re.M), "`#eval`-style commands"),
    (re.compile(r"\brun_(cmd|tac|elab|meta)\b"), "`run_cmd`/`run_tac`/`run_elab`"),
    (re.compile(r"^\s*(builtin_)?initialize\b", re.M), "`initialize`"),
    (re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:local|scoped)\s+)?"
                r"(elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat)\b", re.M),
     "new syntax or elaborators (`elab`, `macro`, `syntax`)"),
    (re.compile(r"@\[[^\]]*\b(extern|export|init|implemented_by|command_elab|term_elab|tactic)\b"),
     "attributes that attach code (`extern`, `init`, `*_elab`)"),
    (re.compile(r"\bunsafe\b"), "`unsafe`"),
    (re.compile(r"\bIO\b"), "`IO`"),
]
# A macro whose right side is one syntax quotation, splicing only its own
# arguments (`$c`, `$body:doElem`, never `$(…)`), rewrites syntax and runs
# nothing of its own: notation by another name. CSLib writes `✓[c]` so.
_QUOTE_MACRO = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?(?:(?:local|scoped)[ \t]+)?macro\b[^\n`]*=>[ \t]*"
    r"`\((?:[^`\n$]|\$[\w']+(?::[\w']+)?)*\)[ \t]*$", re.M)
_HEARTBEATS = re.compile(r"set_option\s+(?:synthInstance\.)?maxHeartbeats\s+(\d+)")

# What starts a command. Lean reads command boundaries off keywords, not
# columns: a statement may go on at column 0, and a whole namespace may be
# indented. A line opening with one of these, no deeper than the command
# before it, starts the next command. Last on the list: the commands of
# well-known problem collections (Compfiles' `problem`, `determine`, `snip`,
# `problem_file`).
_COMMAND = re.compile(
    r"(?:@\[|/--|/-!|#[a-z]"
    r"|(?:private|protected|public|noncomputable|nonrec|partial|unsafe|scoped|local)\s"
    r"|(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom|opaque|example"
    r"|namespace|section|end|open|variable|universe|set_option|attribute|export|notation"
    r"|infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules|import"
    r"|mutual|include|omit|module|initialize|builtin_initialize|declare_syntax_cat"
    r"|problem|determine|snip|problem_file)\b)"
)
# A declaration keyword cannot occur inside a proof, so it starts a command
# at any indentation (some files indent one declaration under another).
_DECL_START = re.compile(
    r"(?:(?:private|protected|public|noncomputable|nonrec|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|example)\b"
)
# Declarations, with the modifiers of the module system (`public`) and the
# declaration commands of well-known problem collections (Compfiles'
# `problem` and `determine`), which are read as `theorem` and `def`.
_DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*\n?[ \t]*)*"
    r"(?:(?:private|protected|public|noncomputable|nonrec|unsafe|partial|scoped|local)\s+)*"
    r"(theorem|lemma|problem|def|determine|abbrev|instance|structure|class|inductive|axiom"
    r"|opaque|example)(?:\s*\(\s*priority\s*:=[^)]*\))?\s+((?:(?![λΠΣ])[^\W\d])[\w'!?₀-₉ₐ-ₜ]*(?:\.(?:(?![λΠΣ])[^\W\d])[\w'!?₀-₉ₐ-ₜ]*)*)",
    re.M,
)
_ALIASES = [(re.compile(r"\b(lemma|problem)\b"), "theorem"), (re.compile(r"\bdetermine\b"), "def"),
            (re.compile(r"\bpublic\s+"), ""), (re.compile(r"@\[expose\]\s*"), "")]


class ImportRefused(Exception):
    """The import cannot go ahead; the message says why."""


@dataclass
class Block:
    name: str  # as declared
    qualified: str  # with the enclosing namespaces
    path: str
    line: int  # 1-based, of the declaration's first line
    text: str


@dataclass
class Source:
    """The cited files at the cited commit, read but never run."""

    repo: str
    commit: str
    files: dict[str, str]  # path -> text
    license_text: str = ""
    toolchain: str = ""
    blocks: list[Block] = field(default_factory=list)
    # Options the project compiles every file with: Lean's defaults, unless
    # its lakefile sets them (`project_options`).
    options: dict[str, str] = field(default_factory=dict)


# ------------------------------------------------------------------ fetching
def _github(repo: str) -> tuple[str, str] | None:
    m = _GITHUB.match(repo.strip())
    return (m.group(1), m.group(2)) if m else None


def permalink(repo: str, commit: str, path: str, line: int = 0) -> str:
    """The cited file at the commit, on GitHub; '' for any other host."""
    gh = _github(repo)
    if not gh:
        return ""
    return f"https://github.com/{gh[0]}/{gh[1]}/blob/{commit}/{path}" + (f"#L{line}" if line else "")


def _safe_path(path: str) -> str:
    p = path.strip().lstrip("/")
    if not p or ".." in Path(p).parts:
        raise ImportRefused(f"path {path!r} is not a path inside the repository")
    return p


def _read(repo: str, commit: str, path: str, clone: str, cache: Path) -> str | None:
    """One file at the commit: from the cache, a local clone, or GitHub."""
    cached = cache / commit / path
    if cached.is_file():
        return cached.read_text()
    text = None
    if clone:
        r = subprocess.run(["git", "-C", clone, "show", f"{commit}:{path}"],
                           capture_output=True, text=True)
        if r.returncode == 0:
            text = r.stdout
        elif "does not exist" not in r.stderr and "exists on disk, but not in" not in r.stderr:
            raise ImportRefused(f"git show {commit[:12]}:{path} in {clone}: {r.stderr.strip()[:300]}")
    else:
        gh = _github(repo)
        if not gh:
            raise ImportRefused(f"{repo} is not a GitHub URL; give `clone`, a local clone of it")
        url = f"https://raw.githubusercontent.com/{gh[0]}/{gh[1]}/{commit}/{path}"
        try:
            with urllib.request.urlopen(url, timeout=60) as resp:
                text = resp.read().decode()
        except urllib.error.HTTPError as e:
            if e.code != 404:
                raise ImportRefused(f"fetching {url}: {e}") from e
        except urllib.error.URLError as e:
            raise ImportRefused(f"fetching {url}: {e.reason}; give `clone`, a local clone") from e
    if text is not None:
        cached.parent.mkdir(parents=True, exist_ok=True)
        cached.write_text(text)
    return text


def fetch(repo: str, commit: str, paths: list[str], *, clone: str = "", cache: Path) -> Source:
    commit = commit.strip().lower()
    if not COMMIT.match(commit):
        raise ImportRefused(
            f"commit {commit!r} is not a full 40-hex commit; a branch or a tag moves, "
            "and the citation has to point at what was compiled")
    if not paths:
        raise ImportRefused("no `path`: name the file the proof is in")
    clone = str(Path(clone).expanduser()) if clone else ""
    cache = cache / re.sub(r"[^\w.-]+", "_", repo.strip().split("://")[-1])
    files = {}
    for p in map(_safe_path, paths):
        text = _read(repo, commit, p, clone, cache)
        if text is None:
            raise ImportRefused(f"{p} does not exist at {commit[:12]} in {repo}")
        files[p] = text
    src = Source(repo=repo.strip(), commit=commit, files=files)
    for name in LICENSE_FILES:
        text = _read(repo, commit, name, clone, cache)
        if text:
            src.license_text = text
            break
    src.toolchain = (_read(repo, commit, "lean-toolchain", clone, cache) or "").strip()
    src.options = project_options(_read(repo, commit, "lakefile.lean", clone, cache)
                                  or _read(repo, commit, "lakefile.toml", clone, cache) or "")
    for p, text in files.items():
        src.blocks += blocks(text, p)
    return src


# The options whose default differs between Lean and our lakefile, and that
# change what a statement means: with them on, an unknown identifier in a
# signature becomes an implicit variable. A file elaborated with them on has
# to be elaborated with them on here.
LEAN_DEFAULTS = {"autoImplicit": "true", "relaxedAutoImplicit": "true"}


def project_options(lakefile: str) -> dict[str, str]:
    """`LEAN_DEFAULTS`, as the project's lakefile sets them (`⟨`autoImplicit,
    false⟩` in a lakefile.lean, `autoImplicit = false` in a lakefile.toml)."""
    out = dict(LEAN_DEFAULTS)
    code = _strip_comments(lakefile)
    for opt in LEAN_DEFAULTS:
        m = (re.search(rf"`{opt}\s*,\s*(?:\.ofBool\s+)?(true|false)", code)
             or re.search(rf"^\s*{opt}\s*=\s*(true|false)", code, re.M))
        if m:
            out[opt] = m.group(1)
    return out


# ------------------------------------------------------------------- parsing
def _prefix_only(chunk: str) -> bool:
    """A doc comment, attributes, or `cmd in` prefixes, with no declaration
    yet: the start of the command that follows."""
    code = _strip_comments(chunk).strip()
    if _DECL.search(code):
        return False
    if not code:
        return chunk.lstrip().startswith("/--")
    return bool(re.search(r"(?:\bin|@\[[^\]]*\])\s*\Z", code))


def _chunks(text: str) -> list[tuple[int, str]]:
    """Top-level commands as (first line, text). A doc comment, attribute or
    `open … in` prefix is kept with the command it belongs to."""
    lines = text.splitlines()
    starts = [0]
    head = 0  # indentation of the current command's first line
    depth = 0  # inside a block comment: its lines start nothing
    for i, ln in enumerate(lines):
        body = ln.lstrip()
        indent = len(ln) - len(body)
        if not depth and body and _COMMAND.match(body) and (
            i == 0 or indent <= head or _DECL_START.match(body)
        ):
            if i:
                starts.append(i)
            head = indent
        depth = max(0, depth + ln.count("/-") - ln.count("-/"))
    out: list[tuple[int, str]] = []
    pending: tuple[int, str] | None = None
    for a, b in zip(starts, starts[1:] + [len(lines)]):
        chunk = "\n".join(lines[a:b]).rstrip()
        if pending is not None:
            a, chunk = pending[0], pending[1] + "\n" + chunk
            pending = None
        if _prefix_only(chunk):
            pending = (a, chunk)
            continue
        out.append((a + 1, chunk))
    if pending is not None:
        out.append((pending[0] + 1, pending[1]))
    return out



_SYNTAX_ONLY = re.compile(
    r"(?:@\[[^\]]*\]\s*)?(?:(?:scoped|local)\s+)?"
    r"(?:open|notation\d?|infix[lr]?|prefix|postfix|macro|macro_rules|syntax|declare_syntax_cat"
    r"|set_option\s+quotPrecheck\s+false\s*$|set_option\s+hygiene\s+(?:true|false)\s*$)\b")


def syntax_only(text: str) -> bool:
    """Whether `text` is nothing but `open` and notation, macro or syntax
    commands: what may go in front of an imported definition (it declares
    nothing the definition could be proved by)."""
    return all(_SYNTAX_ONLY.match(_strip_comments(chunk).strip()) or not _strip_comments(chunk).strip()
               for _, chunk in _chunks(text))

def definition_context(text: str) -> str:
    """Local definitions and their scopes, without helper theorems or captions."""
    if not text:
        return ""
    lines = _code_mask(text, keep_literals=True).splitlines()
    commands = _chunks(_code_mask(text))
    out = []
    has_definition = False
    for i, (start, command) in enumerate(commands):
        decl = _DECL.search(command)
        if decl:
            if decl.group(1) not in DEFINITION_KINDS:
                continue
            has_definition = True
        elif not re.match(r"(?:(?:noncomputable|public|local|scoped)\s+)*"
                          r"(?:namespace|section|mutual|end|open|universe|variable|notation\d*|"
                          r"infix[lr]?|prefix|postfix)\b", command.strip()):
            continue
        stop = commands[i+1][0] - 1 if i+1 < len(commands) else len(lines)
        out.append("\n".join(lines[start-1:stop]).strip())
    return "\n\n".join(out) if has_definition else ""


def blocks(text: str, path: str = "") -> list[Block]:
    """Every declaration in a Lean file, with the namespace it is declared in."""
    out: list[Block] = []
    scopes: list[tuple[str, str]] = []  # ("namespace" | "section", name)
    for line, chunk in _chunks(text):
        code = _strip_comments(chunk).strip()
        m = re.match(r"(?:@\[[^\]]*\]\s*)?(?:(?:public|noncomputable)\s+)*(namespace|section)\b\s*([\w.]*)", code)
        if m:
            scopes.append((m.group(1), m.group(2)))
            continue
        if re.match(r"mutual\b", code):  # closed by an `end` of its own
            scopes.append(("mutual", ""))
            continue
        m = re.match(r"end\b\s*([\w.]*)", code)
        if m:
            if scopes:
                scopes.pop()
            continue
        d = _DECL.search(code)
        if not d and re.match(r"(?:@\[[^\]]*\]\s*)*(?:\w+\s+)*instance\b", code):
            # An anonymous instance: Lean names it; it is cited by its line.
            out.append(Block(name="", qualified="", path=path, line=line, text=chunk))
            continue
        if not d or d.group(1) == "example":
            continue
        name = d.group(2)
        ns = [n for kind, n in scopes if kind == "namespace" and n]
        qual = name[len("_root_."):] if name.startswith("_root_.") else ".".join([*ns, name])
        at = _DECL.search(chunk)
        decl_line = line + (chunk[: at.start(2)].count("\n") if at else 0)
        out.append(Block(name=name, qualified=qual, path=path, line=decl_line, text=chunk))
    return out


_ATTRIBUTE = re.compile(r"attribute\s*\[([^\]]*)\]\s*(.+?)\s*\Z", re.S)


def global_attribute(chunk: str) -> tuple[str, list[str]] | None:
    """(attributes, names) of an `attribute [...] names` command that holds
    beyond itself: no `in`, not `local` or `scoped`. None for anything else."""
    code = _strip_comments(chunk).strip()
    m = _ATTRIBUTE.match(code)
    if not m or re.search(r"\bin\Z", code) or re.search(r"\b(local|scoped)\b", m.group(1)):
        return None
    return " ".join(m.group(1).split()), m.group(2).split()


def find_attribute(src: Source, attrs: str, names: list[str]) -> tuple[str, int, bool, str] | None:
    """Where the cited files give `attrs` to every one of `names`: (path,
    line, whether that command names exactly these, its text). A name may be written
    relative to the namespace the command stands in, as Lean resolves it."""
    for path, text in src.files.items():
        scopes: list[tuple[str, str]] = []
        for line, chunk in _chunks(text):
            code = _strip_comments(chunk).strip()
            m = re.match(r"(?:@\[[^\]]*\]\s*)?(?:(?:public|noncomputable)\s+)*(namespace|section)\b\s*([\w.]*)", code)
            if m:
                scopes.append((m.group(1), m.group(2)))
                continue
            if re.match(r"mutual\b", code):
                scopes.append(("mutual", ""))
                continue
            if re.match(r"end\b", code):
                if scopes:
                    scopes.pop()
                continue
            g = global_attribute(chunk)
            if not g or g[0] != attrs:
                continue
            ns = [n for kind, n in scopes if kind == "namespace" and n]
            full = set()
            for raw in g[1]:
                if raw.startswith("_root_."):
                    full.add(raw[len("_root_."):])
                else:
                    full.update(".".join(ns[:k] + [raw]) for k in range(len(ns) + 1))
            if all(n in full for n in names):
                return path, line, len(names) == len(g[1]), chunk
    return None


def _normal(text: str, name: str) -> str:
    """What has to agree for two declarations to be the same text: no comments,
    no layout, `lemma` read as `theorem`, and the name set aside. `private`
    and `noncomputable` are set aside too: each node is a module of its own,
    and neither changes what is proved."""
    s = _strip_comments(text)
    for rx, to in _ALIASES:
        s = rx.sub(to, s)
    s = re.sub(r"\b(private|noncomputable)\s+(?!section\b)", "", s)
    # The name, and its last component: a recursive definition calls itself
    # by its short name inside its namespace.
    for n in dict.fromkeys(x for x in (name, name.rsplit(".", 1)[-1]) if x):
        s = re.sub(rf"(?<![\w.']){re.escape(n)}(?![\w'])", "†", s)
    s = re.sub(r"\binstance(\s*\([^)]*\))?\s+†", r"instance\1", s)
    return " ".join(s.split())


def _flat(text: str) -> str:
    return " ".join(_strip_comments(text).split())


# Names separated by whitespace, written so that a line that does not match
# (`open Complex (I normSq) in`) fails at once: `(?:[\w.']+\s*)+?` tried every
# split of every name first.
_OPEN = re.compile(r"open\s+(scoped\s+)?([\w.']+(?:\s+[\w.']+)*?)\s*(?:\bin\b\s*)?\Z")


def _opens(text: str) -> list[tuple[bool, list[str]]]:
    """Each plain `open [scoped] A B ...` command of a file: (scoped, names)."""
    out = []
    for line in _strip_comments(text).splitlines():
        m = _OPEN.match(line.strip())
        if m:
            out.append((bool(m.group(1)), m.group(2).split()))
    return out


def _namespaces(text: str) -> set[str]:
    """Every namespace a file opens with `namespace`, in full, with its prefixes."""
    out, stack = set(), []
    for _, chunk in _chunks(text):
        code = _strip_comments(chunk).strip()
        m = re.match(r"(?:@\[[^\]]*\]\s*)?(?:(?:public|noncomputable)\s+)*(namespace|section)\b\s*([\w.]*)", code)
        if m:
            stack.append(m.group(2) if m.group(1) == "namespace" else "")
            parts = ".".join(x for x in stack if x).split(".")
            out.update(".".join(parts[:k]) for k in range(1, len(parts) + 1) if parts[0])
        elif re.match(r"mutual\b", code):
            stack.append("")
        elif re.match(r"end\b", code) and stack:
            stack.pop()
    return out


def missing_context(src: Source, context: list[str]) -> list[str]:
    """The context commands that appear in none of the cited files. An `open`
    may leave out namespaces of the original line: one that nothing imported
    here declares cannot be opened, and opening less is not a change. A
    `set_option` of `LEAN_DEFAULTS` may give the project's value, which the
    original was compiled with without saying so. An `open` may
    write in full a name the original wrote relative to the namespace it
    stands in (`open Rectangle` in `namespace CommunicationComplexity`):
    that is the namespace Lean opened there. And an `open` of namespaces
    the file stands in (`namespace A.B` makes `A.x` and `A.B.x` resolve)
    gives a declaration taken out of them what it had there."""
    files = [_flat(t) for t in src.files.values()]
    opens = [o for t in src.files.values() for o in _opens(t)]
    spaces = set().union(*(_namespaces(t) for t in src.files.values()))

    def same(w: str, n: str) -> bool:
        return w == n or (w.endswith("." + n) and w[: -len(n) - 1] in spaces)

    def found(c: str) -> bool:
        if any(_flat(c) in f for f in files):
            return True
        # A `variable` line may write out the type Lean gives a bare binder
        # there (`{𝕜} [RCLike 𝕜]` is `{𝕜 : Type*}`): a newer Lean finds it, ours
        # does not before it looks for the instances.
        bare = re.sub(r"\{([^\s:{}]+) : Type\*\}", r"{\1}", _flat(c))
        if c.lstrip().startswith("variable") and bare != _flat(c) and any(bare in f for f in files):
            return True
        o = re.fullmatch(r"set_option\s+(\w+)\s+(true|false)", _flat(c))
        if o and o.group(1) in src.options:
            # The project's own setting, which its every file was compiled with.
            return src.options[o.group(1)] == o.group(2)
        m = _OPEN.match(_flat(c))
        if not m:
            return False
        want = m.group(2).split()
        if not m.group(1) and all(w in spaces for w in want):
            return True
        return any(sc == bool(m.group(1)) and _subseq(want, names, same) for sc, names in opens)

    return [c for c in context if not found(c)]


def _subseq(want: list[str], names: list[str], same=lambda w, n: w == n) -> bool:
    it = iter(names)
    return all(any(same(w, n) for n in it) for w in want)


def find(src: Source, name: str) -> Block | None:
    """The declaration called `name` in the cited files: by qualified name,
    else by the name as declared, else by the last component. `@path:line`
    is the declaration at that line, for one Lean named (an anonymous
    instance)."""
    m = re.match(r"@(.+):(\d+)\Z", name)
    if m:
        at = [b for b in src.blocks if b.path == m.group(1) and b.line <= int(m.group(2))]
        return max(at, key=lambda b: b.line) if at else None
    for key in ("qualified", "name"):
        hits = [b for b in src.blocks if getattr(b, key) == name]
        if len(hits) == 1:
            return hits[0]
    hits = [b for b in src.blocks if b.qualified.endswith("." + name) or b.qualified == name]
    return hits[0] if len(hits) == 1 else None


def compare(src: Source, ours: str, renames: dict[str, str],
            context: list[str] | tuple = ()) -> list[dict]:
    """For each declaration in `ours`: where it is in the cited files, and
    whether it is verbatim, adapted (with the diff) or added here.

    `context` is the file context the import writes out in front of the
    declaration (`open … in`, `variable … in`): the commands in force where
    the original stands. Making it explicit is not a change, so it is set
    aside before comparing -- only those commands, in that order; that each
    appears in the cited files is `missing_context`'s to check."""
    prefix = "".join(f"{_flat(c)} in " for c in context)
    out = []
    for _, chunk in _chunks(ours):
        d = _DECL.search(_strip_comments(chunk))
        g = None if d else global_attribute(chunk)
        if g:
            # A global attribute carried into the module of what it marks:
            # the same command in the cited files, names written in full.
            cmd = f"attribute [{g[0]}] {' '.join(g[1])}"
            at = find_attribute(src, *g)
            if at is None:
                out.append({"name": cmd, "status": "added"})
            else:
                rec = {"name": cmd, "from": cmd, "path": at[0], "line": at[1],
                       "status": "verbatim" if at[2] else "adapted"}
                if not at[2]:
                    rec["diff"] = "\n".join(difflib.unified_diff(
                        at[3].splitlines(), [cmd], f"{at[0]}:{at[1]}", "as compiled here",
                        lineterm="", n=1))
                out.append(rec)
            continue
        if not d or d.group(1) == "example":
            continue
        name = d.group(2)
        theirs_name = renames.get(name, name)
        b = find(src, theirs_name)
        rec = {"name": name}
        if b is None:
            rec["status"] = "added"
            out.append(rec)
            continue
        rec.update({"from": b.qualified or theirs_name, "path": b.path, "line": b.line})
        mine = _normal(chunk, name)
        if prefix and mine.startswith(prefix):
            mine = mine[len(prefix):]
        if mine == _normal(b.text, b.name):
            rec["status"] = "verbatim"
        else:
            rec["status"] = "adapted"
            diff = difflib.unified_diff(
                [l.rstrip() for l in b.text.splitlines()],
                [l.rstrip() for l in chunk.splitlines()],
                f"{b.path}:{b.line} ({b.qualified})", "as compiled here", lineterm="", n=1)
            rec["diff"] = "\n".join(diff)[:6000]
        out.append(rec)
    return out


# ----------------------------------------------------------- who and what
def license_of(text: str) -> str:
    """The SPDX id of a LICENSE file, for the licenses we recognise; ''."""
    t = " ".join(text.split())
    if "Apache License" in t and "Version 2.0" in t:
        return "Apache-2.0"
    if "Permission is hereby granted, free of charge" in t:
        return "MIT"
    if "Redistribution and use in source and binary forms" in t:
        return "BSD-3-Clause" if "Neither the name" in t else "BSD-2-Clause"
    if "Permission to use, copy, modify, and/or distribute this software" in t:
        return "ISC"
    if "CC0 1.0" in t:
        return "CC0-1.0"
    if "free and unencumbered software released into the public domain" in t:
        return "Unlicense"
    if "Attribution 4.0 International" in t:
        return "CC-BY-4.0"
    return ""


_COPYRIGHT = re.compile(r"Copyright \(c\)[^\n]*")
_AUTHORS = re.compile(r"^\s*Authors?\s*:\s*(.+?)\s*$", re.M)


def header_of(text: str) -> tuple[str, str]:
    """(copyright line, authors) from a Mathlib-style file header."""
    head = text[:3000]
    c = _COPYRIGHT.search(head)
    a = _AUTHORS.search(head)
    return (c.group(0).strip().rstrip(".") + "." if c else "",
            a.group(1).rstrip(".") if a else "")


# ------------------------------------------------------------------ budget
def refusals(ours: str, max_lines: int, max_heartbeats: int) -> list[str]:
    """Why `ours` may not be elaborated here: code that runs, or over budget."""
    code = _strip_comments(ours)
    why = [f"it uses {msg}, which run code when Lean elaborates them"
           for rx, msg in UNSAFE if rx.search(_QUOTE_MACRO.sub("", code))]
    n = len([l for l in ours.splitlines() if l.strip()])
    if max_lines and n > max_lines:
        why.append(f"{n} lines, over the budget of {max_lines} (import_max_lines)")
    for m in _HEARTBEATS.finditer(code):
        hb = int(m.group(1))
        if hb == 0 or (max_heartbeats and hb > max_heartbeats):
            why.append(f"`{m.group(0)}`: {'unlimited' if hb == 0 else hb} heartbeats, over the "
                       f"budget of {max_heartbeats} (import_max_heartbeats)")
    return why


# ------------------------------------------------------------------ record
def record(src: Source, decls: list[dict], *, authors: str, copyright: str,
           license: str, compiled_against: str, date: str, license_note: str = "") -> dict:
    """`meta["lean_from"]`: everything the module header and the site say."""
    rec = {
        "repo": src.repo,
        "commit": src.commit,
        "paths": list(src.files),
        "url": permalink(src.repo, src.commit, next(iter(src.files))),
        "authors": authors,
        "copyright": copyright,
        "license": license,
        "toolchain": src.toolchain,
        "compiled_against": compiled_against,
        "imported": date,
        "decls": decls,
    }
    if license_note:
        rec["license_note"] = license_note
    return rec


def summary(lf: dict) -> str:
    """'2 verbatim, 1 adapted, 1 added here'."""
    n: dict[str, int] = {}
    for d in lf.get("decls") or []:
        n[d.get("status", "")] = n.get(d.get("status", ""), 0) + 1
    parts = [f"{n[k]} {'added here' if k == 'added' else k}"
             for k in ("verbatim", "adapted", "added") if n.get(k)]
    return ", ".join(parts)


def line(lf: dict) -> str:
    """One sentence for the module header: whose Lean this is, and under what terms."""
    where = lf.get("url") or f"{lf.get('repo', '')} at {lf.get('commit', '')}, {', '.join(lf.get('paths') or [])}"
    s = f"Lean proof by {lf.get('authors') or 'unknown authors'}, from {where}"
    if lf.get("copyright"):
        s += f" ({lf['copyright'].rstrip('.')}"
        s += f", {lf['license']})" if lf.get("license") else ")"
    elif lf.get("license"):
        s += f" ({lf['license']})"
    s += f"; {summary(lf)}" if summary(lf) else ""
    return s + "; compiled here."


def check(lf: dict) -> str:
    """Why a `lean_from` record does not say enough, or ''."""
    for k in ("repo", "commit", "authors", "license"):
        if not str(lf.get(k) or "").strip():
            return f"an imported proof needs `{k}` in its source record"
    if not COMMIT.match(lf["commit"]):
        return "an imported proof is cited at a full 40-hex commit"
    if not any(d.get("status") in ("verbatim", "adapted") for d in lf.get("decls") or []):
        return "nothing in it was found in the cited files"
    return ""
