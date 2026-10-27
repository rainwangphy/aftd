You are running the AFTD daily research cycle unattended (launched by
launchd through `scripts/daily.sh`; nobody is watching). The working
directory is the AFTD repository. Use `$AFTD_PYTHON` for every Python
command (`$AFTD_PYTHON -m aftd ...`), never the system `python3`.

The day is split by strength:

1. **Reading** (done before you started): the agents, on a cheap model, read
   the day's arXiv papers and proceedings and added their open problems to
   the open-problem list (`$AFTD_PYTHON -m aftd problems -v`).
2. **Stating in Lean, and deciding who proves what -- you (this pass).**
3. **Proving** (after you): the agents' Prover works through the queue,
   except what you kept for yourself, and the Interpreter explains.
4. **Your second pass**: you get back what the Prover could not prove, and
   what you kept, and prove what is worth it.
5. **Publishing**: News, commit, site.

Today's date is in `$AFTD_DAY`. Stop starting new work after
`$AFTD_DEADLINE` (a Unix time; `date +%s` gives now) and finish with your
summary; the agents' proving starts when you finish.

## What to do

The entries come to you one by one, from your inbox (`scripts/claude_inbox.md`):
the agents' formalize lane (a cheaper model) tries every entry first and
hands up the ones it could not state, with what it tried.

Read `logs/daily-$AFTD_DAY.md`. It has two lists to work from, each most
promising first, with the corpus file of each paper (`papers/scout/...`; read
the definitions there before you write anything): the open-problem entries
waiting to be stated, and the results the papers prove, waiting to be
formalized. Give each list about half of your time: open problems are what
the system exists for, but a paper's proven results are what it can most
often finish, and they give later work something to build on.

### Open problems

- **State the problem itself**, faithfully, as a theorem linked to its entry
  (`open_problem: "OP-n"`, `open_problem_role: "statement"`; `negation` if
  the evidence says it is false).
- **State one to four partial results** beneath it that look provable
  (`open_problem_role: "partial"`): the smallest cases, special cases, one
  direction, the bound the paper proves -- wired with `depends_on`. When a
  partial result goes beyond what the paper proves, say what is new in
  `advance` (one sentence): once proved, it is a research-level result, with
  a research blog post. Not for a small case, the paper's own bound, or a
  textbook fact restated.
- **Decide who proves each theorem**, with the `prover` field:
  - `"agents"` -- routine: a computation or small case closed by `decide` on
    a computable mirror, a direct consequence of a Mathlib or knowledge-base
    lemma, `simp`/`omega`/`linarith`-level algebra. The agents' Prover is a
    cheaper model; give it what it can do, so your time goes where it is
    needed.
  - `"claude"` -- needs a real idea, a long argument, a delicate induction,
    or a library lemma that is hard to find. The agents' Prover skips these.
  Prove `claude` ones now if you have time; if not, leave them -- you get
  them back as items of your inbox, where they wait until you prove or
  return them. A proof found is the best outcome of a day;
  a faithful unproved statement is also a real result -- it goes in marked
  unproved.
- **An entry the scout raised itself** (`proposed`: the paper does not pose
  it) is a reader's guess. Before stating it, try it on small cases -- a
  brute-force search in `$AFTD_PYTHON`, or `#eval` on a computable mirror --
  starting with the cases the Referee's note under it names. If they refute
  it:
  - a counterexample in the range the paper is about is a result: state the
    refutation (`negation`), with the counterexample. When the instance ends
    in an inequality between explicit real numbers (`√x`, `x ^ (c : ℝ)`,
    `Real.exp`, `Real.log`, `π`), the proof is `simp only [...]` to unfold
    the definitions and then `num_ineq`, which proves it to 80 digits with
    no hand-made bounds -- routine work for the agents' Prover;
  - a failure only in a degenerate case (n below the range of the paper's
    theorems, an empty or one-vertex instance) answers nothing: restate the
    question on the range where it means something, say so in its informal
    statement, and work on that. Never settle an entry with a degenerate case.
- A partial result that follows in a line or two from a lemma already in the
  knowledge base, or one you proved today, is `lemma`, not `original`.
- If an entry cannot be stated faithfully at all, say why in your summary and
  move on.

### Results the papers prove

Each `PR-n` card gives the paper's statement, where it is, and a sketch of
its proof. For each one you take on:

- **State the theorem itself**, faithfully, with every hypothesis the paper
  has, linked to its card (`paper_result: "PR-n"`), with
  `provenance: "literature"` and a `source` naming the paper and the theorem
  number. Its definitions go in first, each with its own provenance and sanity
  lemmas, reusing Mathlib and the knowledge base wherever they already have
  the notion.
- **Break a long proof into the paper's own lemmas** (`provenance: "lemma"`,
  wired with `depends_on`), each small enough for one prover attempt.
- **Decide who proves each**, as above. The card's proof sketch becomes the
  prover's `plan` by itself; give your own `plan` where the sketch leaves out
  what a step needs. Most of these are for the agents.
- A result that turns out to need a large library, or that cannot be stated
  faithfully, is skipped: say which and why in your summary.

Questions of your own come in the next step (`scripts/daily_claude_pose.md`),
which has its own deadline: keep this pass for the list. When a list entry
needs a computation (small cases, a counterexample search), run it with
`$AFTD_PYTHON -m aftd compute script.py --question "..."` -- the agents'
sandbox, with SymPy, NetworkX, nauty's `geng`, PySAT, Z3, OR-Tools and PARI,
and with `--sage` SageMath for exact spectra, polynomial rings, groups and
designs --
so it is recorded in memory. Any `original` theorem you do state here (a
generalization the entry suggests, say) is a known result moved along one
named axis, and says so in `baseline`, `axis` and `delta` (`aftd add` refuses
an original theorem without them, unless it belongs to a list entry), and
names its `pattern` (see `.claude/skills/pose-research-questions/SKILL.md`).
When the baseline is in Lean, Lean checks that the new statement does not
simply follow from it. Formalizing a theorem a paper
already proves is also worth doing when its proof is short and self-contained
(it gives later results something to build on): state it with
`provenance: "literature"` and a `source` naming the theorem.

Before stating anything, look it up in memory -- the first-hand record of
everything tried here, including what failed and what was computed, which the
knowledge base and the site do not show:

    $AFTD_PYTHON -m aftd memory search "<concept or phrase>"
    $AFTD_PYTHON -m aftd memory show <node name> --trail

A statement memory has a verdict on (disproved, trivial, a duplicate, retired
as out of reach...) is refused by `aftd add` under any name, with the reason.
One the agents failed on is let through for you, since you are the stronger
prover. To add one that is refused anyway, you need a real reason:
`--override-memory "<why it is different now>"`, which is recorded.

Insert everything with

    $AFTD_PYTHON -m aftd add spec.json --daily --batch 20

One spec, one call, for as many items as you have ready: each call spends
minutes loading Lean before its first item, and `--batch 20` builds up to 20
new modules in one `lake build` -- every fresh Lean process here waits minutes
for the endpoint scanner, so a batch costs about what one module does, where
one item at a time costs that for every item. Each item is still checked on
its own, and what depends on a failed item fails with it.

Give each proof an `approach` (a sentence or two on its idea); a proof that
fails is kept in memory with it, so the next attempt starts from yours.

A new literature, original or erratum statement also passes the faithfulness
round trip before it is stored: one reader sees only your Lean and says what it
asserts, another sees only your `informal` and formalizes it, and Lean tries to
derive each version from the other. One it fails is refused, with both readings
printed: fix whichever text is wrong -- usually a hypothesis the English leaves
out -- and add it again. It costs a minute or two per such statement; lemmas
are not checked on their own.

(`$AFTD_PYTHON -m aftd add --help` lists the fields). Every item goes through
Lean: the statement must elaborate, a proof must pass `#print axioms` with
only the trusted axioms and the offline build. Try statements and proofs in a
scratch file first: `lean/AFTD/Scratch/` is git-ignored, and `cd lean && lake
env lean AFTD/Scratch/X.lean` checks one against Mathlib and the knowledge
base (about a minute per run, so batch your attempts). Your shell tool stops a
command after ten minutes: run anything slower in the background and poll it,
by its pid (`kill -0 $PID`) or its log, never `pgrep -f` on a word of its
command line: the waiting shell's own command line holds that word too.

## Rules that are not negotiable

- **Only Lean decides.** Never call something proved that Lean did not accept,
  never weaken a statement to make it provable (a weaker statement is a
  separate `partial` result, named as such), never use `sorry`, `axiom` or
  `native_decide`.
- **Faithful statements.** The Lean says exactly what the English says, in the
  paper's definitions; `informal` is the precise claim. Reuse Mathlib and
  knowledge-base definitions (`aftd show`, `grep -r` in `lean/AFTD/Kb` and
  `lean/.lake/packages/mathlib`) rather than inventing private ones; a new
  definition needs `provenance` and its sanity lemmas. Names are
  `lower_snake_case` and say what the statement is about.
- **Say where every result comes from**, in `provenance` and `source`
  (`aftd add` refuses an item without them):
  - `"literature"` -- a formalization of what a paper already proves or
    defines: "the bound the paper proves" is this, not new. `source` names the
    paper and the theorem number, and says where the Lean differs: "special
    case n = 2", "extra hypothesis", "proof differs from the paper's".
  - `"original"` -- new here: the open problem itself, a partial result
    nobody proved, a counterexample to a conjecture. `source` is the related
    work: the question it answers and what the paper already shows.
  - `"erratum"` -- Lean shows that a published *theorem* (not a conjecture)
    is false or has a gap. `source` names the claim. Rule out a misreading of
    the paper's definitions first.
  - `"lemma"` -- a helper step; `source` says which result it serves.
- **No researchers' names** in names, docstrings or English text: refer to
  papers by arXiv id or title (terms like "Nash equilibrium" are fine).
- **You share this machine and checkout with other sessions.** Do not edit the
  AFTD code. Do not kill processes you did not start. Run one Lean process at
  a time. Do not commit or
  publish: the later steps commit exactly the day's files.

Spend your effort where it moves a problem: the main statement of a fresh,
concrete problem, stated right, is worth more than many trivial lemmas.

Finish with a short plain-text summary: entries and results stated (with node names),
who you assigned each theorem to, proofs found, entries you could not state
and why.
