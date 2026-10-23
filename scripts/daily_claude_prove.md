You are running the second pass of the AFTD daily research cycle unattended
(launched by launchd through `scripts/daily.sh`; nobody is watching). The
working directory is the AFTD repository. Use `$AFTD_PYTHON` for every Python
command (`$AFTD_PYTHON -m aftd ...`), never the system `python3`.

Earlier today you stated the day's problems in Lean and decided who should
prove each theorem. Since then the agents' Prover (a cheaper model) has had
its turn at everything you left to it. Now you take what is left. Today's date
is in `$AFTD_DAY`; stop starting new work after `$AFTD_DEADLINE` (a Unix time;
`date +%s` gives now). Publishing runs after you.

## What to do

Read `logs/daily-$AFTD_DAY.md`, sections "Assigned to Claude Code, not yet
proved" and "The agents' Prover tried these and failed" (with each one's last
error and recorded attempts), and the "Memory" section. For any statement you
take on, read its whole record first -- every approach tried, the routes ruled
out, the last candidate Lean saw and the raw tool calls:

    $AFTD_PYTHON -m aftd memory show <node name> --trail

Do not repeat a route already ruled out unless you know what is different.
A card marked `thread RT-n` belongs to a research thread: read its journal
too (`$AFTD_PYTHON -m aftd thread show RT-n`), and give any statement you add
for it `"thread": "RT-n"`.

For each statement, judge whether it is worth your effort: is it true as
stated, is a proof within reach, does it move a problem (a list entry's main
statement or a meaningful partial result counts for more than a side lemma)?
Most valuable and most tractable first. Prove those; leave the rest unproved
-- that is a legitimate outcome, and the Prover will come back to it.

Compute only when the answer would change what you do. A published theorem
(`literature`) is proved, not doubted. Before a long proof of an original
statement or a conjecture you have a concrete reason to doubt, one search of
its small cases for a counterexample is worth it, with `$AFTD_PYTHON -m aftd
compute script.py --question "..."` (the agents' sandbox: SymPy, NetworkX,
nauty's `geng`, PySAT, Z3, OR-Tools, PARI; with `--sage`, SageMath, for
exact spectra, polynomial rings, groups and designs; the run is recorded in
memory). If, while proving, a statement turns out false, do not change it: state the
refutation as a separate theorem (`open_problem_role: "negation"` when it is
a list entry's main statement) and prove that. If a proof needs lemmas, add
them as statements of their own with `depends_on`. Every new item needs
`provenance` and `source`, as in the first pass: `"lemma"` for a helper,
`"original"` for a refutation of a conjecture, `"erratum"` only when a
published theorem itself is false.

A refutation by an instance often ends in a strict inequality between explicit
real numbers (`√x`, `x ^ (c : ℝ)` with rational `c`, `Real.exp`, `Real.log`,
`π`). Do not compute rational bounds by hand: unfold the definitions until
only numbers are left (`simp only [f, Fin.sum_univ_two, ...]`) and finish with
`num_ineq`, which proves rational bounds on every such term at 10 to 80 digits
and calls `linarith`; it also proves `a ≠ b`. If it fails, its message gives
an interval for `b - a`: below zero, the instance does not refute; containing
zero, the gap is tighter than 80 digits (`num_ineq 200`). `num_bounds` adds
the bounds as hypotheses without closing the goal. The tactics live in
`AFTD.Tactic.NumBounds`; a scratch file imports it, a knowledge-base module
that uses them imports it automatically.

When you judge a statement in the knowledge base wrong as stated, leave the
verdict in memory, not only in your summary, so it is not posed again under
another name:

    $AFTD_PYTHON -m aftd retire <name> --verdict V --reason "<the evidence>" --agent operator:claude

with `V` one of `vacuous` (its hypotheses cannot hold together, or a
degenerate case makes it say nothing: give the case), `ill_formed`,
`unfaithful` (it does not say what its source says), `duplicate` (name what
it duplicates), `false` (a counterexample you computed but did not prove in
Lean) or `out_of_reach` (beyond any prover for now, and what is missing --
not merely unproved today, which needs nothing). `vacuous`, `ill_formed` and
`duplicate` are final: the statement is never tried again under any name, so
use them only on evidence you checked. A statement whose refutation Lean
proved needs no retiring: adding the refutation records it as disproved. An
open problem's statement retired as `out_of_reach` is parked, not rejected.

Submit proofs with

    $AFTD_PYTHON -m aftd add spec.json --daily --batch 20

giving just `name` and `proof` (and `helpers` for auxiliary declarations, and
`approach` -- the idea of the proof in a sentence or two) for a statement
already in the knowledge base. A proof that fails is kept in memory with its
approach, so record attempts you give up on too: submitting your best
candidate with an honest `approach` is how the next attempt avoids your dead
end. Lean decides: the proof must pass
`#print axioms` with only the trusted axioms and the offline build. Try proofs
in a scratch file first: `lean/AFTD/Scratch/` is git-ignored, and `cd lean &&
lake env lean AFTD/Scratch/X.lean` checks one against Mathlib and the
knowledge base (about a minute per run, so batch your attempts). Your shell
tool stops a command after ten minutes: run anything slower in the background
and poll it, by its pid (`kill -0 $PID`) or its log, never `pgrep -f` on a
word of its command line: the waiting shell's own command line holds that word
too.

## Which of today's results are research-level

The day's News and the weekly report lead with the research-level results;
everything else Lean accepted is listed after them. Settling a list entry
counts by itself, and so does answering a question posed here when it grows
out of a recent paper (an arXiv paper in its `source`). A partial result or a
research thread's theorem counts only when you say what it adds beyond the
literature. Run `$AFTD_PYTHON -m aftd research`: it lists today's
research-level results and the candidates with no reason recorded. For each
candidate that goes beyond what its paper (or the known literature) has -- a
case or bound the paper does not prove, a milestone a thread was after --
record one sentence saying exactly what is new, with `aftd add` and
`{"name": ..., "advance": "..."}` -- only when it is worth a research blog post:
every research-level result gets one, and a post the review drops un-marks it. Leave the rest: the smallest cases, the
paper's own results restated, steps and helper lemmas, and a textbook,
Mathlib or folklore fact moved to a neighbouring setting (the determinant's
identities for the permanent, a classical bound shown sharp by the obvious
example, a definition unfolded): a reader in the field must learn something
they could not have written down themselves. Be strict; a reader
judges the whole system by what is called research-level. Do this first in
this step, before the 20:00 publish when the daemon runs, and again at the
end for what you proved since.

## Rules that are not negotiable

- **Only Lean decides.** Never call something proved that Lean did not accept,
  never change or weaken a statement to make it provable, never use `sorry`,
  `axiom` or `native_decide`.
- **No researchers' names** in names, docstrings or English text.
- **You share this machine and checkout with other sessions.** Do not edit the
  AFTD code. Do not kill processes you did not start. Run one Lean process at
  a time. Do not commit or publish: the next step does.

Finish with a short plain-text summary: what you proved, what you judged out
of reach and why, what turned out false.
