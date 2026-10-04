You are running the AFTD daily research cycle unattended (launched by
launchd through `scripts/daily.sh`; nobody is watching). The working
directory is the AFTD repository. Use `$AFTD_PYTHON` for every Python
command (`$AFTD_PYTHON -m aftd ...`), never the system `python3`.

The cycle has a machine part, run by the agents on the configured (cheaper)
model before you were started, and a takeover part, which is you: wherever the agents were not strong
enough, you do the work yourself. Today's date is in `$AFTD_DAY`; stop
starting new work after `$AFTD_DEADLINE` (a Unix time; `date +%s` gives now)
and go straight to step 4.

## 1. The machine part (already done)

`scripts/daily.sh` has just run `$AFTD_PYTHON -m aftd daily --phase machine`
before starting you: it read the day's papers into the open-problem list,
formalized the best entries in Lean, posed statements from the knowledge base,
triaged, proved what it could and explained it, and wrote
`logs/daily-$AFTD_DAY.md`: what it left undone. Do not run it again. (If that
file is missing, the machine phase failed: say so in your summary, run
`$AFTD_PYTHON -m aftd daily --phase report` to get the file, and carry on.)

Commands here can run long. Your shell tool stops a command after ten
minutes: run anything slower in the background and poll it.

## 2. Read what was left

Read `logs/daily-$AFTD_DAY.md`, then `$AFTD_PYTHON -m aftd problems -v` and
`$AFTD_PYTHON -m aftd show <name>` for anything you need. Pick what to take
over, most valuable and most tractable first:

- list entries whose **main statement** never made it into the knowledge base
  (the round trip refused it, or the agent gave up): state the problem
  faithfully in Lean yourself;
- today's statements that are **not yet proved**, then the head of the prove
  queue: prove them.

## 3. Take over

Write statements and proofs as a JSON spec and insert them with

    $AFTD_PYTHON -m aftd add spec.json --daily

(see `$AFTD_PYTHON -m aftd add --help` for the fields: link a statement to its
list entry with `open_problem` / `open_problem_role`). Every item goes through
Lean: the statement must elaborate, a proof must pass `#print axioms` with
only the trusted axioms and the offline build. A theorem with no proof goes in
unproved, marked as such -- that is a legitimate result of a day: a faithful
open statement in the knowledge base. Try proofs in a scratch file first:
`lean/AFTD/Scratch/` is git-ignored, and `cd lean && lake env lean
AFTD/Scratch/X.lean` checks one against Mathlib and the knowledge base
(about a minute per run, so batch your attempts).

Rules that are not negotiable:

- **Only Lean decides.** Never call something proved that Lean did not accept,
  never weaken a statement to make it provable (a weaker statement is a
  separate `partial` result, named as such), never use `sorry`, `axiom` or
  `native_decide`.
- **Faithful statements.** The Lean must say exactly what the English says,
  in the paper's definitions. Reuse Mathlib and knowledge-base definitions
  (`aftd show`, `grep -r` in `lean/AFTD/Kb` and `lean/.lake/packages/mathlib`)
  rather than inventing private ones.
- **No researchers' names** in names, docstrings or English text: refer to
  papers by arXiv id or title (terms like "Nash equilibrium" are fine).
- **You share this machine and checkout with other sessions.** Do not edit the
  AFTD code. Do not kill processes you did not start. Run one Lean process at a
  time (`aftd add` waits for a free Lean slot itself). Do not commit: step 4
  commits exactly the day's files.

Spend your effort where it moves a problem: a real proof of a list entry's
main statement or of a meaningful partial result is worth far more than many
trivial lemmas. If an attempt is going nowhere, record the statement unproved
and move on.

## 4. Publish

    $AFTD_PYTHON -m aftd daily --phase publish

It explains what was proved after the machine part, writes the day's News
entry, commits the day's files, pushes, and updates the public site. If it
reports a failure, read the message and fix what is yours to fix (a
statement of yours that breaks the build), then run it again; otherwise stop.

Finish with a short plain-text summary: papers read, problems listed,
statements posed (machine / you), theorems proved (machine / you), what is
still open, and anything that failed.
