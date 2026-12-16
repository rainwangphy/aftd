"""The interpreter: a machine-checked Lean proof, explained in words.

The problem
-----------
Lean is what makes a result here checkable: `#print axioms` either comes back
clean or it does not, and nobody has to trust anybody. But a Lean proof is
written for Lean. `obtain ⟨c, e⟩ := Nat.Partrec.Code.fixed_point₂ hf` is a
diagonal argument to someone who already knows it is one, and a string of
symbols to everyone else -- which is most of the people this knowledge base is
for. The round-trip gate already says in English *what* each theorem asserts.
This says *why it is true*: the argument, step by step, next to the lines of
Lean that carry it.

What it is not
--------------
It is not a verifier. Lean verified the proof; this text is a reading aid, and
every rendering of it says so. That makes it the one component here whose
output is not machine-checked, so it is built to be wrong as rarely as
possible, and caught when it is:

*Grounded in what Lean saw.* With a Lean environment attached, the proof is
re-elaborated with the REPL's `allTactics` option, which returns every tactic
together with the hypotheses and goal it faced. The model explains a proof
whose intermediate states it is *shown*, rather than one it has to imagine. And
every library lemma the proof uses is `#check`ed, so the model reads its actual
type instead of guessing from its name -- a lemma called `card_le_of_subset`
means what its type says.

*Checked mechanically before it is kept.* The explanation comes back
structured -- a sketch, then steps that each cite a range of source lines and
the lemmas they use -- so it can be checked without a model: every cited line
must exist, the steps must cover every tactic of the proof, and every lemma
named must actually occur in the source. A lemma the proof never mentions is
the signature of an invented argument. The check runs inside the terminal
tool, `submit_interpretation`, the way `submit_proof` runs Lean: a submission
that fails it is refused, the findings come back as the tool result, and the
agent fixes the explanation and resubmits. One that still fails when its
submissions run out is kept with its failures attached and flagged, never
silently.

*Tied to the source it explains.* The stored explanation carries a hash of
the Lean source. Renaming or re-proving a node makes it stale, and a stale
explanation is not shown as if it described the current proof.
"""

from __future__ import annotations

import hashlib
import re
import time
from dataclasses import asdict, dataclass, field, replace
from typing import Any

from ..config import Config, ModelSpec
from ..kb import Node, Store
from ..lean import DEFINITION_KINDS, LeanEnv
from .base import Agent, Tool, ToolOutcome
from .prompts import INTERPRETER_SYSTEM
from .roundtrip import symbol_context
from .tools import lean_check_tool

# A Lean identifier, dotted and with the unicode Mathlib uses (`fixed_point₂`,
# `Partrec₂`, `h'`). Deliberately loose: it is used to test whether a name
# *occurs* in the source, never to parse it.
_NAME = re.compile(r"[A-Za-z_Ͱ-Ͽ][\w'!?₀-ₜͰ-Ͽ.]*")

# Words that look like identifiers but are syntax or tactics: never lemmas, and
# not worth a `#check`.
_NOT_LEMMAS = frozenset(
    """
    theorem lemma def abbrev instance structure class inductive where fun by at
    with have show from let in if then else match do return intro intros rintro
    obtain rcases cases induction exact apply refine use constructor left right
    simp simp_all simpa dsimp rw rwa erw nth_rewrite unfold norm_num omega
    linarith nlinarith positivity ring ring_nf field_simp decide aesop tauto
    trivial rfl calc conv congr ext funext by_cases by_contra push_neg contrapose
    exfalso absurd specialize generalize subst change set gcongr bound first try
    repeat all_goals any_goals case next open universe namespace end noncomputable
    private protected set_option only using exists existsi assumption contradiction
    exact_mod_cast push_cast norm_cast zify qify lift interval_cases fin_cases
    split_ifs split symm trans filter_upwards refine' convert choose peel Type
    Prop Sort True False And Or Not Iff Eq sorry this
    """.split()
)

_STR = {"type": "string"}

_INTERPRET_SCHEMA = {
    "type": "object",
    "properties": {
        "summary": {
            **_STR,
            "description": "the proof sketch in two to five sentences: the strategy "
            "and the move that makes it work",
        },
        "steps": {
            "type": "array",
            "description": "the argument in source order; together the steps must "
            "cover every tactic line",
            "items": {
                "type": "object",
                "properties": {
                    "start_line": {
                        "type": "integer",
                        "description": "first source line of this step",
                    },
                    "end_line": {
                        "type": "integer",
                        "description": "last source line of this step (inclusive)",
                    },
                    "claim": {
                        **_STR,
                        "description": "what holds once this step is done, as "
                        "mathematics",
                    },
                    "explanation": {
                        **_STR,
                        "description": "why, in ordinary mathematical language",
                    },
                    "lemmas": {
                        "type": "array",
                        "items": _STR,
                        "description": "lemmas this step uses, spelled exactly as "
                        "in the Lean source",
                    },
                    "automation": {
                        "type": "boolean",
                        "description": "true when an automated tactic closes the "
                        "goal and its reasoning cannot be read off the goal states",
                    },
                },
                "required": ["start_line", "end_line", "claim", "explanation"],
            },
        },
        "glossary": {
            "type": "array",
            "description": "every lemma named in the steps, with what it says",
            "items": {
                "type": "object",
                "properties": {
                    "name": {**_STR, "description": "as written in the source"},
                    "meaning": {
                        **_STR,
                        "description": "its statement in plain mathematical "
                        "language, read off its type",
                    },
                },
                "required": ["name", "meaning"],
            },
        },
        "caveats": {
            "type": "array",
            "items": _STR,
            "description": "anything a reader should know: a step whose reasoning "
            "is hidden in automation, a formal detail with no counterpart on "
            "paper -- empty if there is nothing",
        },
    },
    "required": ["summary", "steps"],
}


def source_hash(source: str) -> str:
    return hashlib.sha256(source.strip().encode()).hexdigest()[:16]


def numbered(source: str) -> str:
    lines = source.rstrip("\n").split("\n")
    width = len(str(len(lines)))
    return "\n".join(f"{i:>{width}} | {line}" for i, line in enumerate(lines, 1))


def names_in(text: str) -> set[str]:
    """Every identifier in `text`, and every dotted suffix of each.

    `Nat.Partrec.Code.fixed_point₂` also yields `Partrec.Code.fixed_point₂`,
    `Code.fixed_point₂` and `fixed_point₂`, so a model that drops a namespace
    the source spelled out is not taken for one that invented a lemma.
    """
    out: set[str] = set()
    for tok in _NAME.findall(text):
        tok = tok.strip(".")
        parts = tok.split(".")
        for i in range(len(parts)):
            out.add(".".join(parts[i:]))
    return out


def _clean_name(name: str) -> str:
    return name.strip().strip("`").lstrip("@").strip()


# ------------------------------------------------------------------ records
@dataclass
class TacticStep:
    """One tactic as Lean elaborated it, with the state it ran against.

    `goals` is the state before it as one string (the REPL's `allTactics`),
    which is what the model is shown. `goals_before` / `goals_after` are the
    same state split into its goals, and the state the tactic left behind,
    from Lean's info tree -- what an infoview shows, and what the site's
    proof stepper shows. `goals_after` is None when the info tree had no node
    for this tactic (an empty list means: no goals left)."""

    line: int
    end_line: int
    tactic: str
    goals: str
    used: list[str] = field(default_factory=list)
    col: int = 0
    end_col: int = 0
    goals_before: list[str] | None = None
    goals_after: list[str] | None = None


@dataclass
class Step:
    start_line: int
    end_line: int
    claim: str
    explanation: str
    lemmas: list[str] = field(default_factory=list)
    automation: bool = False

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> "Step":
        def line(key: str) -> int:
            try:
                return int(d.get(key) or 0)
            except (TypeError, ValueError):
                return 0

        return cls(
            start_line=line("start_line"),
            end_line=line("end_line"),
            claim=str(d.get("claim") or "").strip(),
            explanation=str(d.get("explanation") or "").strip(),
            lemmas=[_clean_name(str(x)) for x in (d.get("lemmas") or []) if x],
            automation=bool(d.get("automation")),
        )


@dataclass
class Interpretation:
    name: str
    summary: str = ""
    steps: list[Step] = field(default_factory=list)
    glossary: dict[str, str] = field(default_factory=dict)
    caveats: list[str] = field(default_factory=list)
    # What the model was shown: "goals" when Lean's per-tactic goal states were
    # available, "text" when it had only the source.
    grounding: str = "text"
    # Failures of the mechanical check that survived every round. Empty means
    # the explanation passed.
    issues: list[str] = field(default_factory=list)
    language: str = "English"
    model: str = ""
    source_hash: str = ""
    rounds: int = 0

    @property
    def ok(self) -> bool:
        return bool(self.summary and self.steps) and not self.issues

    def is_current(self, node: Node) -> bool:
        return self.source_hash == source_hash(node.source())

    def to_meta(self) -> dict[str, Any]:
        """Everything but the name, which is the node's own."""
        meta = asdict(self)
        del meta["name"]
        return meta

    @classmethod
    def from_meta(cls, name: str, d: dict[str, Any]) -> "Interpretation":
        return cls(
            name=name,
            summary=d.get("summary", ""),
            steps=[Step.from_dict(s) for s in d.get("steps", [])],
            glossary=dict(d.get("glossary") or {}),
            caveats=list(d.get("caveats") or []),
            grounding=d.get("grounding", "text"),
            issues=list(d.get("issues") or []),
            language=d.get("language", "English"),
            model=d.get("model", ""),
            source_hash=d.get("source_hash", ""),
            rounds=int(d.get("rounds") or 0),
        )

    @classmethod
    def of(cls, node: Node) -> "Interpretation | None":
        """The explanation stored on `node`, if it still describes its source."""
        d = node.meta.get("interpretation")
        if not d:
            return None
        it = cls.from_meta(node.name, d)
        return it if it.is_current(node) else None

    # ------------------------------------------------------------ rendering
    def disclaimer(self) -> str:
        seen = (
            "the Lean proof and the goal states Lean reported at each step"
            if self.grounding == "goals"
            else "the Lean source alone (no goal states were available)"
        )
        who = f" ({self.model})" if self.model else ""
        return (
            f"Written by a model{who} from {seen}. Lean verified the proof; "
            f"this explanation is a reading aid and is not itself machine-checked."
        )

    def to_markdown(self, source: str, *, heading: str = "###") -> str:
        """The explanation interleaved with the Lean lines each step covers."""
        src = source.rstrip("\n").split("\n")
        out = [f"{heading} Proof sketch", "", self.summary.strip(), ""]
        if self.steps:
            out += [f"{heading} Step by step", ""]
        for i, s in enumerate(self.steps, 1):
            span = (
                f"line {s.start_line}"
                if s.start_line == s.end_line
                else f"lines {s.start_line}–{s.end_line}"
            )
            tag = " *(automation)*" if s.automation else ""
            out += [f"**{i}. {s.claim}** ({span}){tag}", "", s.explanation, ""]
            if s.lemmas:
                out += ["Uses: " + ", ".join(f"`{x}`" for x in s.lemmas), ""]
            code = src[max(0, s.start_line - 1) : s.end_line]
            if code:
                out += ["```lean", *code, "```", ""]
        if self.glossary:
            out += [f"{heading} Lemmas used", ""]
            out += [f"- `{k}` — {v}" for k, v in self.glossary.items()]
            out.append("")
        notes = list(self.caveats)
        notes += [f"Unresolved check: {x}" for x in self.issues]
        if notes:
            out += [f"{heading} Caveats", ""]
            out += [f"- {x}" for x in notes]
            out.append("")
        out += [f"*{self.disclaimer()}*", ""]
        return "\n".join(out)


# ------------------------------------------------------------ the mechanics
def interpretable(node: Node) -> bool:
    """Theorems have arguments to explain; a definition's body *is* its content,
    and the round-trip reading already says what it means."""
    return node.kind not in DEFINITION_KINDS and bool(node.proof.strip())


def coverage_lines(source: str, node: Node, trace: list[TacticStep] | None) -> set[int]:
    """The lines an explanation has to account for.

    With a trace, exactly the lines a tactic starts on -- Lean's own answer to
    "where does the argument happen". Without one, every non-blank line of the
    proof body and of any helper lemmas, which over-approximates (a lone `·` or
    `:= by` counts) but errs toward asking for more explanation, not less.
    """
    n = source.count("\n") + 1
    if trace:
        return {t.line for t in trace if 1 <= t.line <= n}
    lines = source.split("\n")
    body = node.proof.strip()
    at = source.find(body) if body else -1
    first = source[:at].count("\n") + 1 if at >= 0 else 1
    helpers = (node.meta.get("helpers") or "").strip()
    helper_end = helpers.count("\n") + 1 if helpers else 0
    keep = set(range(1, helper_end + 1)) | set(range(first, n + 1))
    trivial = {"", ":=", ":= by", "by", "·", "-/"}
    # The body usually starts on the statement's own line (`theorem … := by`);
    # only the body's part of that line is proof.
    text = {i: lines[i - 1] for i in keep if i <= len(lines)}
    if at >= 0 and first in text:
        text[first] = source[at:].split("\n", 1)[0]
    return {
        i
        for i, line in text.items()
        if line.strip() not in trivial and not line.strip().startswith("--")
    }


# ------------------------------------------------------------ the trace kept
# What the site's proof stepper reads: every tactic with the goals before and
# after it, as Lean reported them. Goal states repeat (one tactic's "after" is
# the next one's "before"), so each distinct goal is stored once, in `goals`,
# and a state is a list of indices into it.
TRACE_VERSION = 1
TRACE_MAX_STEPS = 400  # tactics kept; the rest are counted, not stored
TRACE_MAX_GOAL_CHARS = 3000  # one goal: its hypotheses and its target
TRACE_MAX_GOALS = 12  # goals kept per state; more are counted
TRACE_MAX_CHARS = 250_000  # all distinct goals of one trace together
TRACE_MAX_TACTIC_CHARS = 240
TRACE_MAX_USED = 24


# The suffix a traced copy's declarations get (`Interpreter.trace`).
_FRESH = "_aftdTrace"
_ID_PART = r"(?:«[^»\n]+»|[^\s:({\[⦃.«⟨@,]+)"
_DECL_NAME = re.compile(
    r"(?<![\w.'])(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque)"
    rf"\s+({_ID_PART}(?:\.{_ID_PART})*)"
)


def own_namespaces(source: str) -> bool:
    """Whether `source` declares a dotted name or opens a namespace block --
    which a namespace wrapped around it would shift."""
    return bool(re.search(r"(?m)^\s*namespace\s", source)) or any(
        "." in m.group(1).replace("_root_.", "") for m in _DECL_NAME.finditer(source)
    )


def fresh_copy(source: str) -> tuple[str, dict[int, list[tuple[int, int]]]]:
    """`source` with every declared name made fresh (`foo` -> `foo_aftdTrace`),
    and, by line, where text moved: (column after which, by how much). Names
    keep their namespaces, so the copy resolves every name as the original
    does; uses of the originals are left alone, and still find them."""
    out, shifts, last = [], {}, 0
    for m in _DECL_NAME.finditer(source):
        name, end = m.group(1), m.end(1)
        if name.endswith("»"):
            end -= 1  # «a name» gets the suffix inside its guillemets
        out.append(source[last:end] + _FRESH)
        last = end
        line = source.count("\n", 0, end) + 1
        col = end - (source.rfind("\n", 0, end) + 1)
        shifts.setdefault(line, []).append((col + len(_FRESH), len(_FRESH)))
    out.append(source[last:])
    # A later shift on a line is measured in the copy, after the earlier ones.
    for line, xs in shifts.items():
        acc = 0
        for i, (at, k) in enumerate(xs):
            xs[i] = (at + acc, k)
            acc += k
    return "".join(out), shifts


def split_goals(goals: str) -> list[str]:
    """The REPL's one-string goal state as a list of goals: Lean separates
    them with a blank line, and prints "no goals" for none."""
    text = goals.strip()
    if not text or text == "no goals":
        return []
    return [g.strip("\n") for g in re.split(r"\n\s*\n", text) if g.strip()]


def infotree_states(trees: Any) -> dict[tuple[int, int, int, int], tuple[list[str], list[str]]]:
    """(line, col, end line, end col) -> (goals before, goals after) for every
    tactic node of the REPL's info trees (`infotree: "original"`).

    Several nodes can span the same text -- a tactic sequence of one tactic,
    and that tactic -- and they leave the same state behind; the outermost,
    met first, is kept."""
    out: dict[tuple[int, int, int, int], tuple[list[str], list[str]]] = {}
    stack = list(trees) if isinstance(trees, list) else [trees]
    stack.reverse()
    while stack:
        t = stack.pop()
        if not isinstance(t, dict):
            continue
        node = t.get("node")
        if isinstance(node, dict) and "goalsAfter" in node:
            rng = (node.get("stx") or {}).get("range") or {}
            a, b = rng.get("start") or {}, rng.get("finish") or {}
            if a and b and not rng.get("synthetic"):
                key = (
                    int(a.get("line", 0)), int(a.get("column", 0)),
                    int(b.get("line", 0)), int(b.get("column", 0)),
                )
                out.setdefault(
                    key,
                    ([str(g) for g in node.get("goalsBefore") or []],
                     [str(g) for g in node.get("goalsAfter") or []]),
                )
        stack.extend(reversed(t.get("children") or []))
    return out


def _side_constant(name: str) -> bool:
    """What Lean makes on the side (`foo._simp_1`, `foo.proof_2`,
    `foo.match_1`): nothing a reader would look up."""
    return bool(re.search(r"\.(?:_\w+|proof_\d+|match_\d+)$", name))


def trace_record(steps: list[TacticStep], source: str) -> dict[str, Any]:
    """A trace as it is stored and published, within the size caps.

    Lines are 1-based in `source` (`Node.source()`, which the site prints),
    columns Lean's (0-based, in code points). Each step has `line`, `col`,
    `end_line`, `end_col`, `tactic`, `before` and `after` -- lists of indices
    into `goals`; `after` is None where Lean's info tree did not say -- and
    `used`, the constants it used. Whatever is cut is counted: `steps_total`,
    and `more_before` / `more_after` on a state with too many goals;
    `truncated` says whether anything was cut at all.
    """
    n_lines = source.rstrip("\n").count("\n") + 1
    # Two pools: distinct lines (a hypothesis, the target, a `case` tag), and
    # distinct goals as lists of line indices. Consecutive states differ in a
    # line or two, so this halves a long trace against storing whole goals.
    lines: list[str] = []
    line_ix: dict[str, int] = {}
    goals: list[list[int]] = []
    goal_ix: dict[str, int] = {}
    chars = 0
    truncated = False

    def goal(g: str) -> int:
        nonlocal chars, truncated
        if len(g) > TRACE_MAX_GOAL_CHARS:
            g = g[:TRACE_MAX_GOAL_CHARS] + "\n… (goal truncated)"
            truncated = True
        if g not in goal_ix:
            ids = []
            for ln in g.split("\n"):
                if ln not in line_ix:
                    line_ix[ln] = len(lines)
                    lines.append(ln)
                    chars += len(ln)
                ids.append(line_ix[ln])
            goal_ix[g] = len(goals)
            goals.append(ids)
        return goal_ix[g]

    def intern(state: list[str] | None) -> tuple[list[int] | None, int]:
        nonlocal truncated
        if state is None:
            return None, 0
        more = max(0, len(state) - TRACE_MAX_GOALS)
        truncated = truncated or more > 0
        return [goal(g) for g in state[:TRACE_MAX_GOALS]], more

    ordered = sorted(
        (t for t in steps if 1 <= t.line <= n_lines),
        key=lambda t: (t.line, t.col, -t.end_line, -t.end_col),
    )
    out = []
    for t in ordered:
        if len(out) >= TRACE_MAX_STEPS or chars > TRACE_MAX_CHARS:
            truncated = True
            break
        tactic = t.tactic.strip()
        if len(tactic) > TRACE_MAX_TACTIC_CHARS:
            tactic = tactic[:TRACE_MAX_TACTIC_CHARS] + " …"
        before, more_b = intern(
            t.goals_before if t.goals_before is not None else split_goals(t.goals)
        )
        after, more_a = intern(t.goals_after)
        step: dict[str, Any] = {
            "line": t.line,
            "col": t.col,
            "end_line": max(t.line, min(t.end_line, n_lines)),
            "end_col": t.end_col,
            "tactic": tactic,
            "before": before,
            "after": after,
            "used": [u for u in dict.fromkeys(t.used) if not _side_constant(u)][
                :TRACE_MAX_USED
            ],
        }
        if more_b:
            step["more_before"] = more_b
        if more_a:
            step["more_after"] = more_a
        out.append(step)
    return {
        "v": TRACE_VERSION,
        "source_hash": source_hash(source),
        "lines": lines,
        "goals": goals,
        "steps": out,
        "steps_total": len(ordered),
        "truncated": truncated,
    }


def save_trace(store: Store, node: Node, interp: "Interpreter") -> bool:
    """Keep what `interp` last traced for `node`: the steps, or why there are
    none, so a backfill does not ask Lean again. False when nothing was
    traced at all (no Lean environment)."""
    source = node.source()
    steps = getattr(interp, "last_trace", None)
    error = getattr(interp, "last_trace_error", "")
    elapsed = getattr(interp, "last_trace_elapsed", 0.0)
    if steps:
        store.set_trace(node.id, source_hash(source), trace_record(steps, source),
                        elapsed=elapsed)
        return True
    if error:
        store.set_trace(node.id, source_hash(source), None, error=error, elapsed=elapsed)
        return True
    return False


def stored_trace(store: Store, node: Node) -> dict | None:
    """The trace stored for `node`, if it was taken from its current source."""
    return store.get_trace(node.id, source_hash(node.source()))


# What a model leaves in a field when it tries the tool out: on 29 October 157
# stored explanations (6%) read "test" or "Test summary." and passed every
# other check, so they were kept and published. By 16 December it wrote "dummy",
# "step 1", "foo", and "dummy summary that is not a placeholder", so the rule is
# no longer a list of phrases: a field is refused when every word in it is
# filler, or when it talks about the submission instead of the proof.
_FILLER = frozenset("""
test tests testing tested dummy mock trial foo bar baz qux todo tbd placeholder
placeholders lorem ipsum na step steps claim claims explanation explanations
explain explains expl exp summary sketch overview text description rest remaining
remainder everything else all whole entire full complete overall proof part line
lines range ranges cover covers covering coverage a an the of for to in and is it
this that here from with on by some one two three first second third next last final
""".split())
# "Main theorem" may head a step, but it explains nothing.
_FILLER_PROSE = _FILLER | frozenset(
    "main helper auxiliary lemma lemmas theorem argument".split())
_PROBE = re.compile(
    r"""\b(dummy|test|mock|fake|placeholder)\s+(proof\s+)?(summary|claim|explanation|sketch
            |description|submission)\b | ^\W*(a\s+)?(dummy|test|mock)\s+(text|step)\b
      | \bsummary\s+(dummy|test|placeholder)\b | \bsketch\s+(test|placeholder)\b
      | \bnon-placeholder\b | \bplaceholder\s+check | \bnot\s[^.]{0,40}\bplaceholder\b
      | \b(to|for)\s+(test|testing|check|checking)\s+(the\s+)?
            ((start|end)\s+lines?|line\s+(coverage|ranges?|numbers?)
            |step\s+(boundar|range)|(validator|checker)\s+(coverage|rules|range))
      | \bto\s+test\s+coverage\b
      | \bto\s+see\s+(what|which|if|next)\b.{0,30}\b(lines?|checker|validator|tactics)\b
    """, re.I | re.X)


def is_placeholder(text: str, *, prose: bool = True) -> bool:
    """Whether a field holds trial text rather than mathematics. `prose` is for
    a summary or an explanation; a claim may be as short as "Main theorem"."""
    if _PROBE.search(text):
        return True
    # A formula or a Lean name is content, however short.
    if not text.strip() or re.search(r"[^\w\s.,:;!?…()\[\]'\"–—/&#*`-]|\w_\w", text):
        return False
    words = [w for w in re.findall(r"[^\W\d_]+", text.lower()) if len(w) > 1 or w == "a"]
    return bool(re.search(r"\w\w|\d|^\W+$", text)) and all(
        w in (_FILLER_PROSE if prose else _FILLER) for w in words)


def line_ranges(lines) -> str:
    """{3, 4, 5, 9} as "3–5, 9"."""
    out: list[list[int]] = []
    for x in sorted(lines):
        if out and x == out[-1][1] + 1:
            out[-1][1] = x
        else:
            out.append([x, x])
    return ", ".join(str(a) if a == b else f"{a}–{b}" for a, b in out)


def check_grounding(
    it: Interpretation,
    source: str,
    must_cover: set[int],
    known: set[str] = frozenset(),
) -> list[str]:
    """What is wrong with an explanation, found without asking a model.

    `known` extends the names the source itself contains -- the fully qualified
    constants Lean resolved them to -- so `Finset.card_union_le` is accepted
    where the source wrote `card_union_le` under `open Finset`.
    """
    issues: list[str] = []
    n = source.count("\n") + 1
    if not it.summary.strip():
        issues.append("the proof sketch (`summary`) is empty")
    elif is_placeholder(it.summary):
        issues.append(f"the proof sketch (`summary`) is a placeholder ({it.summary.strip()!r}): "
                      "write the real argument")
    if not it.steps:
        issues.append("there are no steps")
        return issues

    for i, s in enumerate(it.steps, 1):
        if not (1 <= s.start_line <= s.end_line <= n):
            issues.append(
                f"step {i} cites lines {s.start_line}–{s.end_line}, but the source "
                f"has lines 1–{n} and a step must start no later than it ends"
            )
        if not s.claim or not s.explanation:
            issues.append(f"step {i} is missing its claim or its explanation")
        elif is_placeholder(s.claim, prose=False) or is_placeholder(s.explanation):
            issues.append(f"step {i} is a placeholder: say what it shows and how")
        elif s.claim.strip() == s.explanation.strip():
            issues.append(f"step {i}'s explanation only repeats its claim: say how it is shown")
    starts = [s.start_line for s in it.steps]
    if starts != sorted(starts):
        issues.append("the steps are not in source order")

    covered: set[int] = set()
    for s in it.steps:
        covered.update(range(s.start_line, s.end_line + 1))
    missing = sorted(must_cover - covered)
    if missing:
        shown = line_ranges(missing)
        issues.append(
            f"no step explains line(s) {shown} -- every tactic of the proof has "
            f"to belong to some step"
        )

    present = names_in(source) | set(known) | names_in(" ".join(known))
    cited = [x for s in it.steps for x in s.lemmas] + list(it.glossary)
    for name in dict.fromkeys(_clean_name(x) for x in cited):
        if name and name not in present:
            issues.append(
                f"`{name}` is cited as a lemma but does not occur in the Lean "
                f"source -- name only lemmas the proof actually uses, spelled as "
                f"it spells them"
            )
    return issues


def interpreter_spec(cfg: Config) -> ModelSpec:
    """The interpreter's model: the config's `interpreter`, or by default the
    verifier's -- same provider, and it is already the "careful reader" slot."""
    return cfg.interpreter or replace(
        cfg.verifier, max_tokens=max(cfg.verifier.max_tokens, 16000)
    )


class Interpreter(Agent):
    """Explains one proved theorem at a time. (Its weekly report, which tells
    what a whole week's proofs settled, is in `weekly.py`.)"""

    name = "interpret"

    # Goal states can be enormous (a `simp` over a big finset expression), and
    # the explanation needs their shape, not every character.
    MAX_GOAL_CHARS = 1500
    MAX_TRACE_CHARS = 40000
    MAX_SIGNATURES = 60
    # Submissions of trial text that are refused without using up a round.
    MAX_TRIALS = 2

    def __init__(
        self,
        cfg: Config,
        llm,
        store: Store,
        *,
        env: LeanEnv | None = None,
        language: str | None = None,
        log=None,
    ):
        super().__init__(cfg, interpreter_spec(cfg), llm, store, log=log)
        self.env = env
        # What the last `trace` saw, kept for the site's proof stepper
        # (`save_trace`): the steps, or why there are none.
        self.last_trace: list[TacticStep] | None = None
        self.last_trace_error = ""
        self.last_trace_elapsed = 0.0
        self.language = language or cfg.interpreter_language
        # Per-node state the terminal tool checks against; set by `explain`.
        self._it: Interpretation | None = None
        self._source = ""
        self._must_cover: set[int] = set()
        self._known: set[str] = set()
        self._submissions = 0
        self._trials = 0

    def system_prompt(self) -> str:
        return INTERPRETER_SYSTEM

    def tools(self) -> list[Tool]:
        tools = [
            Tool(
                "submit_interpretation",
                "Submit the explanation of the proof. It is checked mechanically "
                "before it is accepted: cited lines must exist, the steps must "
                "cover every tactic in source order, and every lemma named must "
                "occur in the Lean source. A refused submission comes back with "
                "the reasons; fix them and submit again.",
                _INTERPRET_SCHEMA,
                self._submit,
            )
        ]
        if self.env is not None:
            # For when the goal states and signatures given are not enough:
            # `#check` a constant, `#print` a definition, look at what a
            # tactic leaves behind -- rather than guess.
            tools.append(lean_check_tool(self.env))
        return tools

    # ------------------------------------------------------------- Lean side
    _NS = "AFTDInterpret"

    def trace(self, source: str) -> list[TacticStep] | None:
        """Re-elaborate the proof and collect every tactic's goal state.

        The node is already in the environment under its own name, so the copy
        has to be a fresh declaration that still resolves every other name
        exactly as the original does. Two ways, tried in turn:

        * inside a namespace (`AFTDInterpret.foo`); the namespace line shifts
          every position by one. But a dotted name (`theorem Nat.foo`) opens
          its own namespace for its body, and inside the wrapper that is
          `AFTDInterpret.Nat`, not `Nat` -- `count` no longer finds
          `Nat.count`. The same goes for a `namespace` block in the source.
        * renamed in place (`foo_aftdTrace`, `Nat.foo_aftdTrace`), which keeps
          every namespace; positions after a renamed name on its line move
          back by the suffix's length.

        Sources with dotted names or namespaces of their own try the rename
        first.
        """
        self.last_trace = None
        self.last_trace_error = ""
        if self.env is None:
            return None
        text = source.strip()
        wrapped = (f"namespace {self._NS}\n{text}\nend {self._NS}", 1, {})
        copy_text, shifts = fresh_copy(text)
        renamed = (copy_text, 0, shifts)
        tries = [wrapped, renamed] if not own_namespaces(text) else [renamed, wrapped]
        if not renamed[2]:  # nothing to rename: the wrapper is the only way
            tries = [wrapped]
        t0 = time.time()
        r = None
        errors = []
        try:
            for cmd, offset, shifts in tries:
                r = self.env.elaborate(cmd, all_tactics=True, infotree="original")
                if r.ok:
                    break
                errors.append(
                    "timed out" if r.timed_out
                    else "; ".join(d.text[:200] for d in r.errors[:3]) or "did not elaborate"
                )
                if r.timed_out:  # the other way would time out as well
                    break
        except Exception as e:
            self.last_trace_error = f"{type(e).__name__}: {e}"[:500]
            self.log(f"interpret: trace failed: {self.last_trace_error}")
            return None
        finally:
            self.last_trace_elapsed = time.time() - t0
        if r is None or not r.ok:
            # Every way's error: the 2026-10-25 failure kept only the wrapper's,
            # which could not say why the rename failed as well.
            self.last_trace_error = (" | ".join(errors) or "did not elaborate")[:500]
            self.log(
                "interpret: the proof did not re-elaborate for tracing: "
                + self.last_trace_error
            )
            return None

        def back(line: int, col: int) -> int:
            """A column of the elaborated copy, as a column of `source`."""
            return col - sum(k for at, k in shifts.get(line, ()) if col >= at)

        states = infotree_states(r.infotree)
        steps = []
        for t in r.tactics:
            pos, end = t.get("pos") or {}, t.get("endPos") or {}
            key = (
                int(pos.get("line", 0)), int(pos.get("column", 0)),
                int(end.get("line", pos.get("line", 0))), int(end.get("column", 0)),
            )
            before, after = states.get(key, (None, None))
            goals = str(t.get("goals", ""))
            steps.append(
                TacticStep(
                    line=key[0] - offset,
                    end_line=key[2] - offset,
                    tactic=str(t.get("tactic", "")),
                    goals=goals,
                    used=[
                        str(c).removeprefix(f"{self._NS}.").replace(_FRESH, "")
                        for c in (t.get("usedConstants") or [])
                    ],
                    col=back(key[0], key[1]),
                    end_col=back(key[2], key[3]),
                    goals_before=before if before is not None else split_goals(goals),
                    goals_after=after,
                )
            )
        self.last_trace = steps or None
        if not steps:
            self.last_trace_error = "no tactics: a term-mode proof"
        return steps or None

    def lemma_candidates(
        self, source: str, trace: list[TacticStep] | None
    ) -> list[str]:
        """The library constants the proof names, fully qualified where Lean
        told us how it resolved them."""
        written = [
            tok.strip(".")
            for tok in dict.fromkeys(_NAME.findall(source))
            if tok.strip(".") not in _NOT_LEMMAS
        ]
        kb = {w for w in written if self.store.by_name(w) is not None}
        # Anything shaped like a library name; `#check` drops what is not one
        # (locals like `h` and `hc` fall to the shape filter or fail to resolve).
        shaped = [
            w
            for w in written
            if w not in kb and ("." in w or ("_" in w and len(w) > 4))
        ]
        if not trace:
            return shaped[: self.MAX_SIGNATURES]
        # With a trace, Lean says what each written name resolved to: `card_le`
        # under `open Finset` is `Finset.card_le`, and that is the name to
        # `#check`. `simp [foo]` lemmas are not among the used constants (Lean
        # records them as `_simp_N` auxiliaries), so the shaped guesses stay.
        used = {c for t in trace for c in t.used}
        out = []
        for w in written:
            if w in kb:
                continue
            if w in used:
                out.append(w)
                continue
            full = sorted(c for c in used if c.endswith("." + w))
            out.extend(full[:1])
        out += shaped
        return list(dict.fromkeys(out))[: self.MAX_SIGNATURES]

    def signatures(self, names: list[str]) -> dict[str, str]:
        """`#check @name` for each, as Lean prints it. Unknown names are dropped."""
        if self.env is None or not names:
            return {}
        cmd = "\n".join(f"#check @{n}" for n in names)
        try:
            r = self.env.elaborate(cmd)
        except Exception as e:
            self.log(f"interpret: #check failed: {type(e).__name__}: {e}")
            return {}
        out: dict[str, str] = {}
        for d in r.diagnostics:
            if d.severity != "information" or not (1 <= d.line <= len(names)):
                continue
            text = d.text.strip()
            out[names[d.line - 1]] = text if len(text) <= 800 else text[:800] + " …"
        return out

    # ------------------------------------------------------------ the prompt
    def _render_trace(self, trace: list[TacticStep]) -> str:
        blocks, total = [], 0
        for t in trace:
            goals = t.goals.strip() or "(no goals)"
            if len(goals) > self.MAX_GOAL_CHARS:
                goals = goals[: self.MAX_GOAL_CHARS] + "\n  … (truncated)"
            tactic = t.tactic.strip().split("\n")[0][:200]
            block = f"line {t.line}: `{tactic}`\n  goal before:\n    " + goals.replace(
                "\n", "\n    "
            )
            total += len(block)
            if total > self.MAX_TRACE_CHARS:
                blocks.append(
                    f"… {len(trace) - len(blocks)} more tactic(s) omitted for length"
                )
                break
            blocks.append(block)
        return "\n\n".join(blocks)

    def prompt(
        self,
        node: Node,
        source: str,
        trace: list[TacticStep] | None,
        sigs: dict[str, str],
    ) -> str:
        parts = [
            f"Explain the proof of `{node.name}`. Write in {self.language}.",
            "",
            "### The theorem, as stated in English",
            node.informal.strip() or "(no English statement was recorded)",
            "",
            "### The Lean source, with line numbers",
            "```lean",
            numbered(source),
            "```",
            "",
        ]
        if trace:
            parts += [
                "### Lean's goal state before each tactic",
                self._render_trace(trace),
                "",
            ]
        else:
            parts += [
                "### Lean's goal states",
                "Not available for this run. Work from the source, and be explicit "
                "about any step whose effect you cannot determine from it.",
                "",
            ]
        if sigs:
            parts += [
                "### The library lemmas it uses, with the types Lean reports",
                "```lean",
                *sigs.values(),
                "```",
                "",
            ]
        parts += [
            "### Definitions from this knowledge base that it mentions",
            "```lean",
            symbol_context(self.store, source),
            "```",
        ]
        if self._must_cover:
            parts += [
                "",
                "### The lines your steps must cover",
                f"{line_ranges(self._must_cover)} (of 1–{source.count(chr(10)) + 1}). A step "
                "may span several of them, and lines between them.",
            ]
        return "\n".join(parts)

    # ------------------------------------------------------ terminal tool
    def _submit(self, a: dict) -> ToolOutcome:
        it = self._it
        assert it is not None, "submit_interpretation outside explain()"
        self._submissions += 1
        it.rounds = self._submissions
        it.summary = str(a.get("summary") or "").strip()
        it.steps = [
            Step.from_dict(s) for s in (a.get("steps") or []) if isinstance(s, dict)
        ]
        it.steps.sort(key=lambda s: (s.start_line, s.end_line))
        it.glossary = {
            _clean_name(str(g.get("name"))): str(g.get("meaning") or "").strip()
            for g in (a.get("glossary") or [])
            if isinstance(g, dict) and g.get("name")
        }
        it.caveats = [str(x) for x in (a.get("caveats") or []) if x]
        it.issues = check_grounding(it, self._source, self._must_cover, self._known)
        if not it.issues:
            return ToolOutcome("Accepted.", done=True, result=it)
        self.log(
            f"interpret: {it.name}: submission {self._submissions} failed "
            f"{len(it.issues)} check(s)"
        )
        # Trial text is refused without using up a round, a few times: the model
        # is looking for the rules, and the real explanation comes after it.
        trial = any("placeholder" in x for x in it.issues)
        if trial and self._trials < self.MAX_TRIALS:
            self._trials += 1
            self._submissions -= 1
        elif self._submissions >= max(1, self.cfg.interpreter_max_rounds):
            # Out of submissions: keep it, with its failures on display -- but
            # not placeholder text, which would be shown as the explanation.
            if trial:
                it.summary, it.steps = "", []
            return ToolOutcome(
                "Recorded with unresolved issues.", done=True, result=it
            )
        return ToolOutcome(
            "Refused -- the explanation failed these mechanical checks:\n"
            + "\n".join(f"- {x}" for x in it.issues)
            + "\n\nFix them and call `submit_interpretation` again.",
            is_error=True,
        )

    # ----------------------------------------------------------------- entry
    def explain(self, node: Node) -> Interpretation:
        source = node.source()
        it = Interpretation(
            name=node.name,
            language=self.language,
            model=self.spec.model,
            source_hash=source_hash(source),
        )
        if not interpretable(node):
            it.issues = ["only theorems with a proof have an argument to explain"]
            return it

        trace = self.trace(source)
        it.grounding = "goals" if trace else "text"
        sigs = self.signatures(self.lemma_candidates(source, trace))
        self._it = it
        self._source = source
        self._known = set(sigs) | {c for t in (trace or []) for c in t.used}
        self._must_cover = coverage_lines(source, node, trace)
        self._submissions = 0
        self._trials = 0

        run = self.run(
            self.prompt(node, source, trace, sigs),
            max_turns=self.cfg.interpreter_max_turns,
            node_id=node.id,
        )
        if not run.ok and not it.issues and not it.steps:
            it.issues = [f"no explanation was submitted ({run.reason})"]
        return it
