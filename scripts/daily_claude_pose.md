Today's research questions are yours to pose. The agents' Proposer no longer
does this: its model is kept for work that is long rather than hard (reading,
proving lemmas, round trips). Use `$AFTD_PYTHON` for every command, and stop at
`$AFTD_DEADLINE`.

## The goal

Two to four questions that a researcher in the area would want answered, and
that nobody has answered yet. Each comes with the computation that suggests
its answer, is stated faithfully in Lean, and has the ladder of lemmas beneath
it. Better one real question than four textbook ones. A day with no good
question says so in the summary, and that is a fine outcome.

## First: the agents' questions

The proposing lane's Codex sessions (`proposing_lane`; scripts/codex_propose.md)
raise questions, and the ones the Referee passes wait for you: `$AFTD_PYTHON
-m aftd candidates -v` (each says its `source` -- kb, memory, paper, web,
scratch -- and the nodes it rests on). With the proposing lane on, what the
Referee passes is adopted at once (`propose_review` off) and you pose none of
your own: there is nothing here for you.
Review each (ten minutes in all, not more): adopt the ones a researcher would
want answered, with `$AFTD_PYTHON -m aftd candidates adopt QC-n --interest N
--tractability N` -- they join the open-problem list and are the first the
stating queue takes -- and drop the rest with `$AFTD_PYTHON -m aftd
candidates drop QC-n --why "..."` (a textbook fact, settled by a known
result, vague). A hard question is no reason to drop: rate its tractability
low and adopt it; once stated and parked it goes to Codex's deep queue.
Without the proposing lane, pose your own after the review, as below.

## How

1. Read `.claude/skills/pose-research-questions/SKILL.md` and follow it: where
   to look, the patterns, compute before conjecturing, and what gets vetoed.
2. Gather the material: today's gaps file (`logs/daily-$AFTD_DAY.md`: the
   open-problem list and the paper results), today's papers in `papers/`, the
   knowledge base's recent `literature` theorems (`$AFTD_PYTHON -m aftd nodes
   -v`), and memory (`$AFTD_PYTHON -m aftd memory search "<phrase>"`: was it
   tried, refuted, vetoed?).
3. Write down five to eight candidates, each with its pattern and baseline.
4. Compute for each of them. Write a script and run it with

       $AFTD_PYTHON -m aftd compute search.py --question "<what it finds out>" --about <name> --topic <topic>

   It runs in the agents' sandbox (SymPy, NumPy/SciPy, NetworkX, nauty's
   `geng`, PySAT, Z3, OR-Tools CP-SAT, PARI through cypari2; `--timeout`
   seconds, default 120), prints the output, and records the run in memory as
   an experiment with an id. With `--sage` the script runs under SageMath
   (start it with `from sage.all import *`, plain Python syntax; its import
   takes seconds, default timeout 180): worth it for exact spectra and
   characteristic polynomials, polynomial rings and Groebner bases, groups
   (automorphism groups, GAP), combinatorial designs, codes, posets and
   matroids; for a plain search or a SAT question stay without it. Use
   `aftd compute`, rather than a plain `python3`, for every computation a
   question rests on, so that the record is first-hand and the spec can cite
   it. Let the data change the question: most of the time it
   does.
5. Keep the two to four that the data supports and that pass the skill's
   checklist. Be your own harsh referee: if a known result settles the
   question in a few lines, or if it is a textbook fact, drop it.
6. State each one with `provenance: "original"`, `baseline`, `axis`, `delta`,
   `pattern`, a `rationale` (who wants the answer, and why the baseline's proof
   does not give it), `evidence` (what the computations showed, in a
   sentence), and `evidence_ids` (the ids `aftd compute` printed). A question
   that is a piece of a list entry also gets `open_problem` and
   `open_problem_role`. Beneath it go the lemmas a proof would need, wired
   with `depends_on`; definitions get sanity lemmas as usual.
7. Decide who proves what, as in the first pass: lemmas a prover can finish go
   to the agents, and the main statement stays with you if it needs an idea.
   A refutation that the computation found goes in as its own theorem (role
   `negation` for a list entry), with the instance checked in Lean. A
   question you keep that needs more than a day is a candidate for a research
   thread, which the next step (`scripts/daily_claude_threads.md`) may open.

Insert with `$AFTD_PYTHON -m aftd add spec.json --daily --batch 20`, as in the first pass;
the same rules hold there (memory, round trip, triviality probe, the axis
check against the baseline).

## In your summary

For each question, give: its name, its pattern, the computation in one line
(with the experiment id), why it is worth asking, and who is proving it. For
each candidate you dropped, say in a word why.
