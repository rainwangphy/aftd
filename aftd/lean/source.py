"""Lean source as text: declaration names, module paths, banned constructs.

Everything here is a pure function of the source string -- no Lean process is
involved -- so the knowledge base, the agents' tools and the publishing scripts
can all use it without a REPL.
"""

from __future__ import annotations

import re
import unicodedata

_IDENT_SPLIT = re.compile(r"[^A-Za-z0-9']+")

# Declaration kinds that introduce a *concept* rather than assert something about
# one. They are treated differently everywhere: they are `proved` as soon as they
# elaborate (there is nothing to prove), their bodies are what a back-translation
# has to unfold, and they are the one thing the Proposer may not originate.
DEFINITION_KINDS = frozenset(
    {"def", "abbrev", "instance", "structure", "class", "inductive"}
)

_DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*\n?[ \t]*)*"
    r"(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom|opaque|example)"
    r"(?:\s*\(\s*priority\s*:=[^)]*\))?\s+((?:(?![λΠΣ])[^\W\d])[\w'!?₀-₉ₐ-ₜ]*(?:\.(?:(?![λΠΣ])[^\W\d])[\w'!?₀-₉ₐ-ₜ]*)*)",
    re.MULTILINE,
)

# Constructs that would let an agent smuggle in an unchecked assumption or a
# non-terminating definition. `axiom` and `native_decide` are also caught by the
# axiom check; these are rejected earlier with a clearer message.
BANNED = [
    (re.compile(r"^\s*axiom\s", re.M), "`axiom` declarations are not allowed"),
    (
        re.compile(r"\bnative_decide\b"),
        "`native_decide` is not allowed (it adds Lean.ofReduceBool)",
    ),
    (
        re.compile(r"^\s*(unsafe|partial)\s+def\b", re.M),
        "`unsafe`/`partial` definitions are not allowed",
    ),
    (re.compile(r"@\[\s*implemented_by"), "`@[implemented_by]` is not allowed"),
    (
        re.compile(r"\bimport\b"),
        "drop the `import` line -- Mathlib and every proved knowledge-base node are already in scope",
    ),
]


def _spelled(ch: str) -> str:
    """`δ` -> ` Delta `, `₁` -> `1`; ASCII and punctuation unchanged."""
    if ch.isascii() or not ch.isalnum():
        return ch
    if (d := unicodedata.digit(ch, None)) is not None:
        return str(d)
    words = unicodedata.name(ch, "").split()
    return f" {words[-1].capitalize()} " if words else " "


def module_suffix(name: str) -> str:
    """`myhill_nerode_iff` -> `MyhillNerodeIff` (a legal, case-stable module name).

    A letter outside ASCII is spelled out (`mono_δ` -> `MonoDelta`), because
    dropping it made `mono_δ` and `mono_ε` one module, the second overwriting
    the first.
    """
    parts = [p for p in _IDENT_SPLIT.split("".join(map(_spelled, name))) if p]
    return "".join(p[:1].upper() + p[1:] for p in parts) or "Anon"


def module_of(name: str, domain: str = "") -> str:
    """`AFTD.Kb.Tcs.MyhillNerodeIff`, or `AFTD.Kb.MyhillNerodeIff` with no domain.

    The knowledge base is browsed by people, and 68 modules in one directory,
    ordered by nothing but the alphabet, put `Equilibria` between
    `DataStructures` and `Graphs`. The curriculum has two levels; so does this.
    """
    seg = f"{module_suffix(domain)}." if domain else ""
    return f"AFTD.Kb.{seg}{module_suffix(name)}"


def declared_names(source: str) -> list[str]:
    return [m.group(2) for m in _DECL_RE.finditer(source) if m.group(1) != "example"]


def private_declared_names(source: str) -> set[str]:
    """Source names whose axiom reports use Lean's generated private prefix."""
    names = set()
    for m in _DECL_RE.finditer(_strip_comments(source)):
        prefix = m.string[m.start():m.start(1)]
        modifiers = re.sub(r"@\[[^\]]*\]", "", prefix).split()
        if m.group(1) != "example" and "private" in modifiers:
            names.add(m.group(2))
    return names


_NAME_TOKEN = re.compile(r"[A-Za-z][A-Za-z0-9]*")
_QUANTIFIED = re.compile(r"[∀∃]\s*([^,:()\[\]{}⦃⦄]+)")
_BINDER_GROUP = re.compile(r"[({\[⦃]\s*([^:()\[\]{}⦃⦄]+?)\s*:")
_OPENERS, _CLOSERS = "([{⦃", ")]}⦄"


def _binder_region(statement: str) -> str:
    """The part of a signature before the conclusion's colon.

    Found by depth, because types are full of colons and only the one at
    paren-depth zero separates the binders from what is being claimed.
    """
    depth = 0
    for i, ch in enumerate(statement):
        if ch in _OPENERS:
            depth += 1
        elif ch in _CLOSERS:
            depth -= 1
        elif ch == ":" and depth == 0:
            return statement[:i] if statement[i : i + 2] != ":=" else statement
    return statement


def binder_names(statement: str) -> set[str]:
    """Every variable the declaration binds, lowercased.

    Both the declaration's own binders and anything a `∀`/`∃` introduces in the
    conclusion -- a name can overreach either way.
    """
    names: set[str] = set()
    for m in _BINDER_GROUP.finditer(_binder_region(statement)):
        names.update(w.lower() for w in m.group(1).split() if w[:1].isalpha())
    for m in _QUANTIFIED.finditer(statement):
        names.update(w.lower() for w in m.group(1).split() if w[:1].isalpha())
    return names


def name_overreach(name: str, statement: str) -> list[str]:
    """Words in the declaration's name that are really just bound variables.

    `p_subset_np_inter_conp` over `(P NP : Language α → Prop)` reads, to anyone
    scanning an index, as a theorem about P and NP. It is not: it holds of any
    two predicates, and `NP` is a variable the statement quantifies away. The
    Lean is right and the informal text can be honest about it while the *name*
    still promises a specificity the statement does not have -- which the
    round-trip cannot see, since it compares the Lean with the English and both
    agree.

    One-letter words are ignored: `p` in a name is too generic to be a claim.
    """
    bound = binder_names(statement)
    return [t for t in _NAME_TOKEN.findall(name) if len(t) >= 2 and t.lower() in bound]


def rename_declaration(source: str, new_name: str) -> str:
    """Rewrite the name of the first declaration in `source`.

    Used to elaborate two versions of the same statement side by side without a
    name collision. Textual, but it edits exactly the span `_DECL_RE` matched as
    the name, so binders and the conclusion are untouched.
    """
    m = _DECL_RE.search(source)
    if not m:
        return source
    return source[: m.start(2)] + new_name + source[m.end(2) :]


def banned_constructs(source: str) -> list[str]:
    """What `source` uses that is not allowed. Comments are not code: a proof
    whose comment says it no longer needs `native_decide` is not refused for
    it (and one that does use it is caught here, and by `#print axioms`)."""
    code = _strip_comments(source)
    return [msg for rx, msg in BANNED if rx.search(code)]


# ------------------------------------------------------------ fingerprints
# A statement is the same statement whatever it is called and whatever its
# bound variables are called. The knowledge base used to recognise a repeat only
# by its name, so a statement retired as false came straight back as
# `foo_v2` -- or as `foo` again, with `n` renamed `m`. These functions reduce a
# declaration to a canonical text that is equal for exactly those variations,
# without Lean: the elaborated-type fingerprint (`LeanEnv.elaborated_type`)
# catches the notational ones on top.

_IDENT_TOKEN = re.compile(r"[^\W\d][\w'!?₀-₉ₐ-ₜ]*(?:\.[^\W\d][\w'!?₀-₉]*)*")
_NUMBER_TOKEN = re.compile(r"\d+(?:\.\d+)?")
_LINE_COMMENT = re.compile(r"--[^\n]*")
_SIMPLE_IDENT = re.compile(r"[^\W\d][\w'!?₀-₉ₐ-ₜ]*\Z")
_DECL_HEAD = re.compile(
    r"((?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*)"
    r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque)"
    r"(\s+)([A-Za-z_][A-Za-z0-9_.'!?]*)"
)
# What introduces a bound variable inside a type: the quantifiers, the lambdas,
# and the big operators. The names run up to the comma, the arrow, or the
# membership/`in` of a big operator.
_BINDER_INTRO = re.compile(
    r"(?:∀|∃!|∃|λ|\bfun\b|∑|∏|⋃|⋂|⨆|⨅)\s*((?:[^,↦∈]|=(?!>))*?)\s*(?:,|=>|↦|∈|\bin\b)"
)
_GROUP = re.compile(r"[({\[⦃]\s*([^:()\[\]{}⦃⦄]+?)\s*:")


def _strip_comments(src: str) -> str:
    """`src` without its comments: block comments (nested, as Lean nests
    them) and line comments."""
    out, i, depth = [], 0, 0
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if not depth:
            out.append(src[i])
        i += 1
    return _LINE_COMMENT.sub(" ", "".join(out))


def _group_names(text: str) -> list[str]:
    """Names bound by `(a b : T)`-style groups, when every word is a plain name.

    `(x + y : ℝ)` and `(Nat.succ n : ℕ)` are type ascriptions, not binders;
    treating `Nat.succ` as a bound name would make two different statements
    canonically equal. A group whose words are not all simple names is skipped.
    """
    names = []
    for m in _GROUP.finditer(text):
        words = m.group(1).split()
        if words and all(_SIMPLE_IDENT.match(w) for w in words):
            names += [w for w in words if w != "_"]
    return names


def bound_names(statement: str) -> list[str]:
    """Every variable a declaration binds, in order of first appearance.

    Unlike `binder_names` this keeps case and order, because it is used to
    rename them -- and it is careful about what counts: in the binder region
    every bracketed group is a binder, in the conclusion only what a
    quantifier, lambda or big operator introduces.
    """
    region = _binder_region(statement)
    names = _group_names(region)
    for m in _BINDER_INTRO.finditer(statement):
        chunk = m.group(1)
        if _GROUP.search(chunk):
            names += _group_names(chunk)
        else:
            head = chunk.split(":")[0]
            names += [w for w in head.split() if _SIMPLE_IDENT.match(w) and w != "_"]
    seen: dict[str, None] = {}
    for n in names:
        seen.setdefault(n, None)
    return list(seen)


def canonical_statement(statement: str, body: str = "") -> str:
    """The declaration as a canonical string: same for renames, re-spacing,
    comments, a `lemma`/`theorem` swap and alpha-renamed bound variables.

    The body takes part only when given (a definition's body is its content;
    a theorem's proof is not part of what it claims).
    """
    src = _strip_comments(f"{statement.strip()} {body.strip()}".strip())
    name = ""
    m = _DECL_HEAD.search(src)
    if m:
        name = m.group(4)
        kw = "theorem" if m.group(2) == "lemma" else m.group(2)
        src = src[: m.start()] + f"{kw} _" + src[m.end() :]
    rename = {n: f"x{i}" for i, n in enumerate(bound_names(src), 1)}
    if name:
        rename.setdefault(name, "_self")
    tokens: list[str] = []
    i = 0
    while i < len(src):
        ch = src[i]
        if ch.isspace():
            i += 1
            continue
        m = _IDENT_TOKEN.match(src, i)
        if m:
            tok = m.group(0)
            head, dot, rest = tok.partition(".")
            if tok in rename:
                tok = rename[tok]
            elif dot and head in rename:
                tok = f"{rename[head]}.{rest}"
            tokens.append(tok)
            i = m.end()
            continue
        m = _NUMBER_TOKEN.match(src, i)
        if m:
            tokens.append(m.group(0))
            i = m.end()
            continue
        tokens.append(ch)
        i += 1
    return " ".join(tokens)


def fingerprint(text: str) -> str:
    import hashlib

    return hashlib.sha256(text.encode()).hexdigest()[:20]


def type_fingerprint(elaborated: str) -> str:
    """The fingerprint of an elaborated type (`LeanEnv.elaborated_type`).

    Lean's output still names the binders it was given, so it is normalised
    like any statement before it is hashed.
    """
    return fingerprint(canonical_statement(f"theorem _ : {elaborated}"))


def statement_fingerprint(kind: str, statement: str, body: str = "") -> str:
    """The text-level fingerprint memory keys on. A definition includes its body."""
    return fingerprint(
        canonical_statement(statement, body if kind in DEFINITION_KINDS else "")
    )


def negation_prop(statement: str) -> tuple[str, str]:
    """`theorem t (n : ℕ) (h : 2 < n) : P n` -> `¬ (∀ (n : ℕ) (h : 2 < n), P n)`.

    Returned as (prefix commands such as `open Foo in`, the proposition).

    What a refutation has to prove. Built here rather than written by the model,
    so that a Lean-checked refutation is a refutation of *this* statement and not
    of something nearby.
    """
    src = _strip_comments(statement.strip()).rstrip(":=").rstrip()
    m = _DECL_HEAD.search(src)
    if not m:
        raise ValueError("not a declaration")
    prefix, rest = src[: m.start()].strip(), src[m.end() :]
    region = _binder_region(rest)
    if region == rest:
        raise ValueError("no `:` before the conclusion")
    binders, concl = region.strip(), rest[len(region) + 1 :].strip()
    prop = f"¬ (∀ {binders}, {concl})" if binders else f"¬ ({concl})"
    return prefix, prop
