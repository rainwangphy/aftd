# A deep session on an open problem (Codex, or Claude Code standing in)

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

## Reuse what AFTD learned (read first)

- `state/techniques/INDEX.md`: the methods behind AFTD's own research
  results, one note each, with the Lean declarations that carry them. Read
  the notes near your problem before choosing a route; a route that reuses
  one is preferred, and says which.
- `$AFTD_PYTHON -m aftd tools list`: computations other sessions kept as
  tools. Use one with `aftd compute SCRIPT --use NAME`; when you write a
  computation others would write again, add it (`aftd tools add --file
  MOD.py --by <you>`: docstring first, a `_selftest()`).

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
top-tier result: it waits for every deep session while its bottleneck
moves. Aim for the general theorem -- a proof for every case, by a
structural argument -- not for the next special case; special cases are
worth stating only as evidence for the general route or as its lemmas.
Each session continues from the last note: leave the next one a plan.

**Spend the session on the bottleneck.** The lemmas around it -- the
routine steps, the cases the route already handles -- go to the agents
(`"prover": "agents"`) as soon as they are stated; their lanes prove them
while you work. Your hours go to the one step the route stands or falls on:
a new idea for it, a computation that tests it, a counterexample that kills
it and points to the next route. Earlier campaigns proved 26 of 27
blueprint lemmas and left the main question where it was: lemmas proved are
not progress unless the bottleneck changed.

**Name the bottleneck in Lean.** The blueprint's `## Bottleneck` section
opens with one line, `Lean: \`name\``: the statement in the knowledge base
that is the step the route stands or falls on, stated (with `aftd add`)
before the session ends. If you think it may be false, name its negation
too: `Lean: \`name\`, \`not_name\``. Replace it when the route changes.

**Lean decides whether it moved, not the note.** A session moved when a
statement on that `Lean:` line as the session began is proved before the
next session begins -- by you, or by the agents you handed it to. Lemmas
around it, a rewritten blueprint, a new `Lean:` line, a computation: none
of these count by themselves (three campaigns ran 15 sessions each, every
note saying "moved", and none came near its main statement). With no
`Lean:` line the session counts as unchanged. After
`campaign_stall_sessions` sessions in a row that did not move, the
campaign gets one last session to finish its partial results and then
ends. So pick a bottleneck statement one session can settle: the smallest
step the route truly needs, not the whole problem. Still begin the closing
note with `Bottleneck: moved -- <what>` or `Bottleneck: unchanged`, for the
next session.

A campaign has a blueprint, `state/campaigns/<statement>.md`, kept across
sessions; read it before anything else and leave it current before you
finish (an hourly check reports a session that did not). Write the first
one from the session notes (`aftd inbox show`) and the knowledge base if
there is none. Keep it short and true, in this order:

1. **Goal**: the statement, and why settling it is top (or say it is not).
2. **Literature**: what is known, with links, checked when.
3. **Route**: the argument from the main statement down, as a tree of
   lemmas by their knowledge-base names in `backticks` (`aftd campaign`
   reads their status from them), each marked proved, stated (whose:
   agents or you), or still informal. A route abandoned stays, one line
   saying why.
4. **Bottleneck**: first the `Lean:` line naming it (above), then the one
   step the route stands or falls on, and what has been tried on it.
5. **Next**: what the next session does first.

Special cases count only as evidence or as lemmas of the general route:
a session that proves the next case and nothing toward the general step
has not advanced the campaign, and the blueprint should say so. Before
calling the main statement settled, check the literature on the web once
more and say what you checked; a result already known is not top.
`aftd campaign` shows every campaign's sessions, blueprint and lemmas.

## A harvest item

An item whose `why` says "a long campaign's last session" ends a campaign.
Take no new route. Its sessions usually leave results nearly done: lemmas
checked in scratch Lean but not through the offline build, a computed
counterexample not yet stated, a conditional theorem not yet submitted.
Read the blueprint's Route and Next and the last notes, and finish them:

1. Submit what passed scratch Lean and see it through the offline build;
   state and refute each computed counterexample in Lean.
2. For each result finished, check the literature on the web (and the
   paper the problem comes from): what does it add? One that goes beyond --
   a conditional form of the main statement, a counterexample to a natural
   strengthening, a new case or bound -- is research-level: record what is
   new in one sentence with `aftd add` and `{"name": ..., "advance": "..."}`,
   as in `scripts/daily_claude_prove.md` ("Which of today's results are
   research-level"); a blog post and its tier review follow. Be strict: a
   helper lemma or the paper's own result restated is not.
3. Leave the blueprint current with a last **Ended** section: what was
   finished, what is research-level, and where the next attempt would
   start.

Close with `aftd inbox return IN-n --note "..."`: what was finished, what
was marked research-level, and where a next attempt would start. The main
statement stays open, so `done` is refused.

## Work it

1. Compute first, when the answer changes what you do: small cases, the
   structure of extremal examples, a search for a counterexample when the
   evidence is thin (`$AFTD_PYTHON -m aftd compute script.py --question
   "..."`). A computed counterexample is a result: state it and refute the
   statement in Lean. A search that needs more than a few minutes -- SAT,
   ILP, an enumeration over many cases -- goes in the background:
   `aftd compute script.py --question "..." --about NAME --long HOURS` queues
   it (up to a day, several cores) and you go on; it is recorded as an
   experiment when it ends. Start every session with `aftd jobs list --about
   NAME`: what the last ones queued has finished or is still running. Write
   the script to print its findings and progress as it goes, so a run cut
   off at its hours still says how far it got.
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
