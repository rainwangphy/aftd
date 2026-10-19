The research threads are yours. A thread is a hard question kept up across
days: an open problem's main statement, or a question posed here that the
computations support, too hard for one day. Without threads such a question
is stated, kept for you, and then never looked at again, because the next day
brings its own papers. Use `$AFTD_PYTHON` for every command, and stop at
`$AFTD_DEADLINE`.

## Start

    $AFTD_PYTHON -m aftd thread today

It prints the threads whose turn it is today (the least recently worked
first), each with its goal in Lean, its journal (what every earlier session
tried, found, and left as the next step), the statements proved for it and the
ones still open beneath it, the proof attempts memory recorded on them, and
the experiments run for it. Read all of it before you do anything: the
journal's last `next` is where you start, and a route the journal or memory
rules out is not tried again unless you know what is different.

## Free slots

When fewer threads are active than allowed, the output lists candidates. Open
one only if it deserves several days: a question a researcher in the area
wants answered, with a reason to think it is within reach (partial results
proved beneath it, a computation that points at the answer, a known technique
that might extend). Not a statement that is merely unproved, and not one a
known result settles. With nothing worth it, leave the slot free.

    $AFTD_PYTHON -m aftd thread open <node name> --why "<who wants the answer, and why it may be within reach>" --agent operator:claude

A question you posed today and kept for yourself is a natural candidate.

## A session

Work each of today's threads in turn, at most half of the time each. The
deadline is a limit, not a target: when a thread's next step is done, or you
have no idea that is new against its journal, log it and stop.
Progress on a thread is one of:

- **a proof**: of the goal, or of a statement beneath it that a proof of the
  goal needs (a special case, one direction, the smallest open case, a lemma
  the argument rests on);
- **a refutation**: a counterexample, checked in Lean, of the goal or of the
  approach's key lemma (role `negation` when the goal is a list entry's main
  statement);
- **a better ladder**: the goal broken into statements a prover can finish,
  wired with `depends_on`, each one with a plan.

Add new statements with `aftd add spec.json --daily --batch 20` as in the other passes,
with `"thread": "RT-n"` on each, so they count for the thread; give the agents
(`"prover": "agents"`) the steps they can finish -- their prove step runs
after you -- and keep the ones that need an idea. Compute when the answer
changes what you try next (`aftd compute script.py --question "..." --thread
RT-n`), not to confirm what is already known. Try proofs in a scratch file
first, as in the stating pass.

## Before you stop: log every thread you worked

    $AFTD_PYTHON -m aftd thread log RT-n --tried "<the routes this session took>" --found "<what came out, with names and experiment ids>" --next "<the concrete first step for the next session>"

Every thread in today's turn gets an entry, also when nothing worked: the
`next` you write is where the next session starts, so make it specific (a
lemma to prove, a case to compute, an idea to test), never "keep trying".
Progress is not read from your entry: the knowledge base says which of the
thread's statements are proved, and a thread with no statement proved in
three sessions in a row pauses itself so its slot goes to another question.

When the work shows the question is not worth more days (it is out of reach
for a reason you can name, or it turned out to be a known result or a
degenerate question), close it with that reason:

    $AFTD_PYTHON -m aftd thread close RT-n --why "<the reason>"

A thread whose goal is proved or refuted closes itself.

## In your summary

For each thread: what was tried, what was proved or refuted (names), and the
next step you logged. For each thread you opened or closed, why.
