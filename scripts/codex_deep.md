# A deep session on an open problem (Codex)

The item is the main statement of an open problem -- a paper's own open
conjecture, or the case it leaves open -- or a partial case of one, parked
because the agents' attempts cannot reach it. Nobody else works on it: the
statement waits for these sessions. You have up to `$AFTD_DEEP_MINUTES`
minutes on it in this session. Spend them: this is the one place in AFTD
where a problem gets hours, so do not return it after a first failed idea.
Stop taking new routes when `date +%s` is past `$AFTD_SESSION_END` minus 20
minutes, or the item's time is up, and leave the record (below).

The mathematics follows `scripts/daily_claude_prove.md` in full: only Lean
decides, statements are faithful, no `sorry`, `axiom` or `native_decide`,
proofs pass the offline build. Its parts about the pass itself (a list to
choose from, a quota, a deadline) do not apply.

## Start from what is known

- `$AFTD_PYTHON -m aftd show NAME` and `$AFTD_PYTHON -m aftd memory show NAME
  --trail`: the statement, every attempt on it and the notes of earlier deep
  sessions (the item's `tried` has the last one). Do not repeat a route
  recorded as dead without saying what is different this time.
- The paper (`papers/scout/...`, the entry in `$AFTD_PYTHON -m aftd problems
  show OP-n`): what the authors proved, the small cases they checked, why
  their method stops. The partial results already in the knowledge base
  (`$AFTD_PYTHON -m aftd memory search "<concept>"`) are lemmas you can use.

## The literature, on the web

You have live web search. Use it before choosing a route and before calling
anything new: what is known about the question (arXiv, the authors' later
papers, surveys, MathOverflow), who has the best partial results, and how
close they come. Put what you find, with links, in the note you leave. A
result already in the literature is not new, however it was found.

## A campaign item

An item whose `why` says "a long campaign" is a statement chosen for a
top-tier result: it waits for every Codex session until it is settled, with
no limit on sessions. Aim for the general theorem -- a proof for every case,
by a structural argument -- not for the next special case; special cases are
worth stating only as evidence for the general route or as its lemmas.
Each session continues from the last note: leave the next one a plan.

## Work it

1. Compute first, when the answer changes what you do: small cases, the
   structure of extremal examples, a search for a counterexample when the
   evidence is thin (`$AFTD_PYTHON -m aftd compute script.py --question
   "..."`). A computed counterexample is a result: state it and refute the
   statement in Lean.
2. Choose a route and split it into lemmas. State them with `aftd add` (as in
   `scripts/daily_claude_state.md`); give the ones the agents can finish to
   them (`"prover": "agents"`) -- their lanes prove those while you work on
   the hard step -- and keep the core ones (`"prover": "claude"`).
3. Try proofs in `lean/AFTD/Scratch/` first (`cd lean && lake env lean
   AFTD/Scratch/X.lean`, minutes per run: batch your attempts, run long ones
   in the background and poll with `ps -p $PID`).
4. Settling it is not the only result. A new case beyond what the paper
   proves (the next value of n, a weaker bound, one direction of an
   equivalence) is research-level by itself: state it as its own statement
   and prove it.

## At the end

- Proved or refuted in Lean: `aftd inbox done IN-n --note "<what settled it>"`.
- Otherwise `aftd inbox return IN-n --note "..."`: the route you took, the
  lemmas you added (by name) and which are proved, where it stops and what
  the next session should try. The statement stays parked, out of the
  agents' way, and the next deep session on it starts from this note.
  Record every route you gave up on with its `approach` when you submit, so
  memory has it too.
- Taken and not worked at all: `aftd inbox release IN-n`.
