# Design

## The agents

Automatically formalize **theoretical disciplines** with Lean 4 + Mathlib. Three agents collaborate around a
**theorem dependency DAG** and continuously produce machine-verified theorems.

The curriculum has two levels: **domain → topic**. TCS is one domain (24 topics);
the others are optimization, probability & statistics, logic & foundations,
game theory & economics, and physics. Adding a new domain means appending a block of data to `aftd/kb/curriculum.py`.

* **Manager** owns the DAG: it reviews new statements, splits stuck hard theorems into ladders of lemmas, maintains acyclicity,
  and decides the direction of the next round based on coverage.
* **Proposer** works under a given domain/topic: it both **transcribes known results from the literature** and **poses
  new statements of its own** (generalizations, converses, bridges across topics), and when necessary can also propose **new concepts**, but before naming a concept
  it must first search Mathlib and the knowledge base, and use what already exists. Every item must pass Lean type-checking and the **two-way
  round-trip check**. Posing its own questions follows the skill `.claude/skills/pose-research-questions`: start from the open problems
  and new results of papers, state the posing pattern, and **compute small cases before conjecturing**: the pitch must cite a
  `compute`/`experiment` run in this very invocation, or explain why there is no small case to compute; the Referee sees the code and the output.
  `compute` runs Python in a bubblewrap sandbox (SymPy, SciPy, NetworkX, PySAT, Z3, OR-Tools CP-SAT, PARI, nauty `geng`;
  no network, no access to user files, time and memory limited), with the environment given by `compute_python`; when `compute_sage_python` is configured,
  SageMath is also available (`engine: "sage"` / `aftd compute --sage`, a separate conda environment, suited to exact spectra and characteristic polynomials,
  polynomial rings and Gröbner bases, groups (GAP), and combinatorial designs); what comes out of a computation is only evidence, and conclusions still have to pass Lean.
* **Prover** proves **one** node at a time; when it cannot prove it, it reports in a structured way (`request_decomposition`),
  rather than pushing on blindly or quietly proving something weaker.

The scheduler itself is **not an LLM**: what to do, when to give up, and when to split are all decided by deterministic rules on the DAG.
The agents supply only judgment (what is worth writing, how to prove it, how to split it). This division of labor is
the key to long unattended runs that do not drift.

**Two tiers.** The three agents above use cheap models (Gemini Flash, DeepSeek Flash) and prove all day inside a resident daemon. What they
cannot do goes to an inbox and is handled by the **frontier agents**: Claude Code and Codex, each opening sessions according to its own
quota and time windows. The main statements of open problems also have a Codex-only **deep queue**, giving each item several
hours. See [daily-loop.md](daily-loop.md).

## Why it stays orderly even when theorems are complex

| Mechanism | Effect |
|---|---|
| **One node = one Lean declaration** | No giant files that grow without bound; every unit of work has a controlled size. |
| **Bounded Prover context** | The Prover sees only the target statement + the **signatures** (not the proofs) of its direct dependencies + retrieved Mathlib lemmas. As the knowledge base grows from 10 to 1000 entries, the prompt size stays essentially unchanged. |
| **Names must live up to their content** | Researchers browse the knowledge base by name, so a name is a claim about content. `p_subset_np_inter_conp` with bound variables `(P NP : Language α → Prop)`: it actually holds for any two predicates, `NP` is quantified away, yet in the index it reads like a result about P and NP. Such cases are **mechanically rejected** (a word in the name is a quantified-away bound variable), before any model call. The round-trip check is blind to this: Lean and the informal text agree, and what disagrees is the name versus both. A name that borrows a **named theorem** (`konig_...` that is not König) is left to Manager triage. |
| **No reinventing concepts** | The Proposer both transcribes known results from the literature and proposes its own new statements and (occasionally) new concepts. But a new definition must either cite the literature or **prove it has searched**: an `original` `def` must have actually run `mathlib_find_decl`/`mathlib_grep` **and** `kb_search` in this invocation, otherwise it is rejected before any model call. Privately restating `NP` would cut the statement off from all lemmas in the library about the real `NP`, and everything downstream would silently inherit the break. |
| **Two-way round-trip check** | Each statement is translated once in each direction, and both sides must agree for it to be accepted. **Lean → natural language**: a model that cannot see the informal text reads only the Lean (and the unfolded definitions) and writes out what it actually asserts, then compares against the Proposer's claim. **Natural language → Lean**: another model that cannot see the Proposer's Lean rewrites a signature from the informal text alone; first **Lean itself** tries to derive the two from each other (if it succeeds, that is a machine-verified verdict), and only if that fails are the two signatures handed to a model to compare. A mismatch is sent back, the Proposer revises and resubmits, for at most `roundtrip_max_rounds` rounds. |
| **`#print axioms` is the only judge** | Only `propext` / `Classical.choice` / `Quot.sound` are accepted. This one rule shuts out `sorry` (`sorryAx`), `native_decide` (`Lean.ofReduceBool`), and `axiom`s declared by the agent itself. An LLM saying "I proved it" does not count. |
| **Structured escalation path** | Being stuck is not failure. The Prover calls `request_decomposition` to hand over the lemmas it needs (already type-checked) + an assembly plan; the Manager reviews and adds them to the DAG, and the parent node automatically returns to the queue to wait for the sublemmas to be proved. |
| **Depth and split budgets** | `max_depth` and `max_decompositions` are hard caps. If a node still cannot be proved after splitting to the limit, it is retired rather than recursed on forever. |
| **Cycle check on every edge** | `Store.add_edge` rejects any edge that would form a cycle, so the DAG is always a DAG. |
| **Two-level coverage drives topic selection** | Each topic has a `target`; within the **active domains** the scheduler picks the next topic by `deficit / (1 + open)` and down-weights recently used topics. "Cover all relevant areas" is guaranteed mechanically, not by hope. |
| **Manager triage** | New statements are re-reviewed periodically: duplicates, trivial ones, vacuous ones, and those that do not match the mathematics are rejected outright. **New definitions** get particular scrutiny: a wrong definition of `NP` would make every downstream "proof" meaningless. |
| **Long-term memory, mechanical interception** | The knowledge base (and the website) keep only successful results; memory is the first-hand record and holds more: for every attempt (successful or not), the line of thought, the step where it got stuck, the routes ruled out, the last candidate proof and the raw tool-call trace; for every experiment (`#eval`/`decide` small cases), the code and output; and the verdict on every rejected statement. Statements are recognized by **fingerprint** (names removed, bound variables α-renamed, comments stripped; plus the elaborated type when Lean is available), so resubmitting the same statement under a new name or new variable names is rejected at the sole write entry `add_declaration`, before any model call, with the reason and "what must hold before retrying". `disproved`/`vacuous`/`trivial`/`duplicate_of` are never retried; `out_of_reach` is released when the relevant lemma gets proved, when a stronger prover (Claude Code) is available, or when the cooldown has expired and the knowledge base has grown. Query with `aftd memory search/show`. |
| **Disproofs are judged by Lean** | When the Prover believes a statement is false, the counter-statement is constructed mechanically from the statement's own signature (`¬ (∀ bound variables, conclusion)`), and only if it is proved is it recorded as `disproved`; if it is not proved, the counter-statement is queued. |
| **Triviality probe** | Before an `original`/`literature` theorem enters the knowledge base, a fixed automation combination and `exact?` are each tried once within the heartbeat limit: if `exact?` directly finds an existing lemma it is rejected as a duplicate; an `original` that automation proves is rejected as trivial; a trivial `literature` transcription is entered directly as proved. |
| **Definitions must carry sanity lemmas** | The prompt mandates that a new definition come with lemmas saying "some object does satisfy it / some object does not satisfy it"; concepts already in Mathlib must be reused directly and may not be privately redefined. |

## Architecture

```
                    ┌──────────────────────────────┐
                    │  Orchestrator (deterministic │
                    │  scheduler)                  │
                    │  picks domain/topic / node / │
                    │  manages budgets             │
                    └───────┬──────────────┬───────┘
            ready nodes     │              │  frontier short / periodic
                            ▼              ▼
                    ┌──────────┐    ┌────────────┐    ┌──────────┐
                    │  Prover  │    │  Proposer  │    │ Manager  │
                    └────┬─────┘    └─────┬──────┘    └────┬─────┘
      submit_proof │  request_decomposition │ submit_statements │ add_lemma / reject
                   ▼                       ▼                    ▼
                    ┌─────────────────────────────────────────────┐
                    │        KnowledgeBase (sole write entry)     │
                    │  unique names · acyclic · no proved without │
                    │  Lean verification                          │
                    └───────┬─────────────────────────┬───────────┘
                            ▼                         ▼
                 ┌────────────────────┐   ┌────────────────────────┐
                 │ SQLite: nodes/edges/│   │ Resident Lean REPL      │
                 │ domains/topics/     │   │ import Mathlib once 90s │
                 │ events/token usage  │   │ then ~10ms per check    │
                 └────────────────────┘   └────────────────────────┘
```

### The resident REPL is the key performance decision

Each time a `lake env lean` process is started to `import Mathlib`, it takes **~57–90 seconds**. The Prover's
"write proof → read error → revise" loop is 60 tool calls per round, which would be an hour.

With a resident `leanprover-community/repl` process: **the first import takes about 90s, and every check afterwards takes 5–60ms**.
Declarations already proved in the knowledge base accumulate in the live process through the environment chain and never need to be re-imported:

```
base_env   = import Mathlib
kb_env     = base_env + all proved nodes (replayed in topological order)
check a candidate proof → run on kb_env, discard the resulting new env
proof passes            → commit, kb_env advances
```

On disk, `lean/AFTD/Kb/*.lean` holds one module per node, used for the **independent offline re-verification** by `lake build`
(`python3 -m aftd verify`), i.e. the reproducibility guarantee that does not depend on the REPL.

The Lean options the REPL applies are kept in sync with `[leanOptions]` in `lean/lakefile.toml`
(`Config.lean_options` is the single source). Otherwise the REPL would be more lenient than offline re-verification, producing
false positives of the kind "the REPL passes, `lake build` fails".

## Faithfulness: from the literature to Lean, then read back in both directions

Lean can only guarantee that "this proof proves this signature". It knows nothing about whether "this signature is the theorem you meant to state".
A reversed quantifier order, a reversed direction of implication, a hypothesis written into the conclusion, a definition that happens to be equivalent to `True`:
all of these pass type-checking perfectly and then produce a **machine-verified wrong theorem**. That is worse than no
proof, because it looks like progress.

So a statement must pass two gates unrelated to Lean to enter the knowledge base.

### 1. The Proposer transcribes known results, and also poses new ones

The Proposer does not merely copy textbooks. There are three kinds of provenance, and every submission must declare which one:

| provenance | What it is | What `source` holds |
|---|---|---|
| `literature` | A theorem or **definition** written in the literature, faithfully transcribed | A specific citation: `Sipser, Thm 1.70`, `Cook 1971`, a corpus path |
| `lemma` | An intermediate lemma on the way to a known result, not separately named in the literature | The goal it serves |
| `original` | **Posed by the Proposer itself**: a statement no one has written down (a generalization, a converse, a special case worth naming, a bridge across topics), or in a few cases a **concept** no one has studied | The source anchoring the concept; `rationale` must be filled in; for a new concept `prior_art` must also be filled in |

The prompt explicitly requires a batch to **deliberately mix** the three: all transcription never catches up with the textbook,
all self-invented drifts away from the discipline. `original` is where the knowledge base goes beyond "formalizing a textbook".

#### No reinventing concepts, but new concepts are allowed

This rule is not "no new concepts": a field grows by naming things no one has named, and a system that can only
transcribe definitions will never catch up with the textbook it is transcribing. The rule is narrower, and is about **looking before naming**:

* **Human researchers have already studied this concept** → use theirs: their name, their formulation, and cite them.
  Privately restating `NP`, `Language.IsRegular`, or some Mathlib structure is not a neutral
  choice: it cuts your statement off from **all lemmas** in the library about the real concept, and readers cannot connect
  your theorem to anything they already know. This is the most harmful thing that can enter the knowledge base, because everything built on it
  silently inherits the problem.
* **No one has studied it** → then pose your own. Mark `provenance: "original"`, and in `prior_art`
  write what you searched for and why what you found does not fit. This is a legitimate contribution.

A new definition (`def`/`abbrev`/`structure`/`class`/`inductive`/`instance`) therefore stands on one of two
grounds, and the system **mechanically checks which one you claim**:

| provenance | Acceptance condition |
|---|---|
| `literature` | Must have a real `source` citation. Complexity classes that Mathlib lacks and that really must be built here, but `NP` comes from Arora & Barak and `TimeBounded` from Sipser. |
| `original` | Must have **actually searched in this invocation**: `mathlib_find_decl` or `mathlib_grep`, **and** `kb_search`. Rejected outright if not searched: the difference between the two cases can only be established by looking. Plus `prior_art` recording what was found. |

Rejection happens **before any model call**, at no cost.

All the system can check is that "this question was asked". **Whether the concept is really new is the Manager's judgment during triage**:
it re-searches on its own, rejects a duplicate and names which existing concept is duplicated, accepts one for which there really is nothing,
and checks whether it comes with sanity lemmas.

A new **statement** has no such requirement: generalizations, converses, bridges across topics, propose freely, they should be proposed. Only concepts need a search first.

#### Where the literature comes from

Every topic in `aftd/kb/curriculum.py` carries a list of canonical references: the textbooks and papers researchers in the field
actually read:

```bash
python3 -m aftd papers refs --topic np_completeness
#   Cook 1971, The complexity of theorem-proving procedures
#   Levin 1973, Universal sequential search problems
#   Karp 1972, Reducibility among combinatorial problems
#   Garey & Johnson, Computers and Intractability
#   Arora & Barak, ch. 2
```

This list goes into the Proposer's prompt, and it also has a local corpus (`papers/`) that can really be
read: `paper_index` shows what is there, `paper_search` searches for a concept by regex, `paper_read` reads the context, and
`paper_fetch` pulls an arXiv paper on the spot. To fill the corpus:

```bash
python3 -m aftd papers add 2301.04246 --subdir tcs --topics interactive
python3 -m aftd papers add-file ~/refs/sipser-ch4.pdf --subdir tcs \
        --topics computability --title "Sipser, ch. 4"      # .pdf needs pdftotext
python3 -m aftd papers list
```

It also runs with an empty corpus (degrading to only the reference list in the prompt), but much weaker.
For details see [papers/README.md](../papers/README.md).

In Manager triage, each provenance is reviewed separately: `literature` is checked against its source,
`lemma` is checked for whether it really leads to the goal it claims, and `original` has no source to check,
so it is judged by its `rationale`: what should be accepted is accepted, but any use of a concept no one recognizes is rejected.

### 2. Two-way round-trip check: Lean consistent **and** natural language consistent

One direction is not enough. Back-translation (Lean → English) catches "Lean says something other than the caption", but
cannot catch a caption written so vaguely that it fits any back-translation. So it is also done the other way round:
**seeing only the English and not the Proposer's Lean**, independently rewrite a signature; a vague English
produces a different formalization, and that is where it gets exposed. It passes only if both directions pass.

For each candidate statement, **before** it is written into the DAG:

```
Proposer hands in (informal English, Lean signature)
   │
   ├─ [Lean → English] blind back-translation: sees only the Lean + the **definition bodies** of the knowledge-base definitions it uses,
   │   cannot see the informal text, and writes what this Lean actually asserts
   │        ↓
   │   compare: quantifier order / direction of implication / which are hypotheses / domain / strength of bounds / vacuous or not
   │        → faithful | imprecise | mismatch (+ vacuous)
   │
   └─ [English → Lean] blind formalization: sees only the informal text + the available definitions (cannot see the original Lean),
       independently writes a signature, and lists every place where "the English did not pin it down and I had to choose myself"
            ↓
       ① Lean tries first: take one side as a hypothesis (`:= sorry`) and use tactics to derive the other
            ↓
       ② only if tactics cannot derive it is it handed to a model to compare the two signatures
            → equivalent | weaker | stronger | different (+ english_ambiguous)
```

**Overall verdict**: both directions must pass. English direction `mismatch` or `vacuous` → sent back;
Lean direction `weaker` / `stronger` / `different` → sent back. `unknown` (Lean cannot decide,
or the blind formalization step errors) **does not count as failure**: absence of evidence is not evidence against.

**Blindness** is the key to the whole design. A model that sees both texts will rationalize one side into agreement with the other;
a model that sees only one side must read what is actually written. In back-translation the knowledge base's own definitions are **expanded together with their definition
bodies** (recursively two levels); otherwise `IsRegular L` is just a name, and an `IsRegular` that happens to equal `True`
is exactly what this gate is meant to catch.

#### Lean's mutual-derivation probe: what can be decided by machine is not put to a model

`roundtrip_lean_probe` lets Lean first judge on its own whether the two signatures are the same statement. It has two layers,
because they need different degrees of caution:

| Layer | Tactics used | Why it is trustworthy |
|---|---|---|
| **defeq** | `exact h` / `intros; exact h` / `apply h` | `exact` succeeds only when the goal is defeq to the hypothesis, so it **cannot bypass the hypothesis**. This layer therefore needs no control. It catches exactly the most common case: two ways of writing the same statement. |
| **search** | `solve_by_elim` / `tauto` / `simp_all` / `aesop` | These **can prove the goal outright by themselves**, in which case the "derivation" proves nothing. So each time a **control with the hypothesis removed** is paired, and if the control also passes the result is void. |

The control in the second layer is not theoretical fussiness: `∃ m : ℕ, n ≤ m` and `∃ m : ℕ, n < m` are two different
statements, but `aesop` can prove both outright; without a control, the probe would judge them equivalent.
(This false positive really occurred during implementation.)

Measured:

| Two signatures | Probe verdict |
|---|---|
| `(n : Nat) : n + 0 = n` vs `(m : Nat) : m + 0 = m` | `equivalent` (machine-verified) |
| `(n : Nat) : n + 0 = n` vs `: ∀ n : Nat, n + 0 = n` | `equivalent` (machine-verified) |
| `L.length = L.reverse.length` vs `List.length L = List.length (List.reverse L)` | `equivalent` (machine-verified) |
| `∃ m, n ≤ m` vs `∃ m, n < m` | `unknown` → handed to the model (judged `weaker`) |
| `∀ w, ∃ p, ...` vs `∃ p, ∀ w, ...` | `unknown` → handed to the model |

When judged `equivalent` it **short-circuits directly** without calling the comparison model: a machine-verified equivalence has nothing to debate,
and it saves a call. On deep statements the probe is almost always `unknown`, which is expected: when it hits, it is a verdict,
and when it misses, it stays silent.

#### Handling

| verdict | Handling |
|---|---|
| Both directions pass | Insert |
| English `imprecise` | Insert, but the stored informal is replaced by the **verified** read-back text (the original claim is kept in `meta.proposer_informal`) |
| English `mismatch` / `vacuous` | Sent back, with the blind-read text attached |
| Lean `weaker`/`stronger`/`different` | Sent back, with the independently written signature attached, and "which places your English did not pin down" |
| `error` / `unknown` | Insert but flagged, handed to Manager triage: a network failure should not lose a statement |

The "several rounds back and forth" is done by the Proposer's own tool loop: being sent back is a rejected submission, and the Proposer
revises with the two reports and resubmits, at most `roundtrip_max_rounds` (default 3) rounds for the same declaration,
after which it is discarded. Often what should change is the **English**: a caption that can be formalized in two ways
cannot be verified against either. In Manager triage one can also see each node's verdicts in both directions, the blind-read text, and the blind formalization.

To review nodes already in the library after the fact:

```bash
python3 -m aftd audit --name REComplete -v      # a single node
python3 -m aftd audit --domain tcs --write      # a batch, writing the verdict back to meta
python3 -m aftd audit --all --lean              # rerun even those already passed, and enable the Lean probe
```

`--lean` warms up a REPL (about 90s) to enable the mutual-derivation probe; without it only the model compares the two signatures,
which is weaker but opens in seconds.

Configuration:

```json
{
  "verifier": {"model": "claude-opus-5", "effort": "high", "max_tokens": 8000},
  "roundtrip": true,
  "roundtrip_forward": true,
  "roundtrip_lean_probe": true,
  "roundtrip_probe_timeout": 30,
  "roundtrip_max_rounds": 3,
  "papers_fetch": true
}
```

`verifier` is the model used for back-translation, blind formalization, and the two comparisons (at most four short structured
calls per statement per round, three when the Lean probe judges equivalent; it can be cheaper than the proposer/prover, but
**must not read worse than them**: it is the only gate between a wrong formalization and a "machine-verified wrong theorem").

* `roundtrip: false` — turn the whole gate off, going back to relying only on Lean elaboration.
* `roundtrip_forward: false` — do only Lean → English, saving two calls; the cost is that vague captions
  are no longer caught.
* `roundtrip_lean_probe: false` — do not let Lean try mutual derivation, and let only the model compare the two signatures
  (fewer Lean elaborations, but the only machine-verified part is lost).
* `roundtrip_probe_timeout` — the cap in seconds on each probe elaboration (default 30). A check
  runs at most six times, and an unbounded `aesop` would burn the 180s used for proofs; a probe that needs to think that long is
  not the kind of "cheap machine verdict" it is supposed to give anyway.

## Layout

```
aftd/
  cli.py           command line
  config.py        configuration (including active_domains, lean_options)
  orchestrator.py  deterministic scheduler
  kb/              knowledge base
    store.py           SQLite: nodes, edges, domains/topics, events, usage; topological order, cycle detection, ready queue
    knowledge_base.py  sole write entry, maintains all invariants
    curriculum.py      domain → topic curriculum, coverage targets, and canonical references
    open_problems.py   the open problem list and the papers the scout has read; status is derived from linked nodes
  agents/          the LLM-driven parts
    base.py            tool loop
    tools.py           tools shared by several agents
    proposer.py / prover.py / manager.py
    interpreter.py     explains proofs in plain language
    weekly.py          the interpreter's weekly report: what Lean accepted during the week
    scout.py           daily paper reading: fetch → screen → close reading → open problem list
  daily.py         daily loop: read → formalize → review → prove → explain → news, commit, publish
    roundtrip.py       two-way round-trip check: Lean ⇄ natural language (each blind), plus the Lean mutual-derivation probe
    prompts.py         system prompts of the agents
  search/          what the agents read
    retrieval.py       Mathlib / knowledge-base retrieval (pure-Python regex, full-library scan in 0.3s)
    literature.py      paper corpus: index / regex search / reading + arXiv fetching (HTML, PDF if none)
    feeds.py           daily new papers: arXiv categories + conferences (comment field), open-problem passage extraction
  lean/            dealing with Lean
    source.py          plain-text handling of Lean source: declaration names, module paths, forbidden constructs
    repl.py            resident Lean REPL process pool + environment chain
    env.py             verification layer: elaboration, axiom check, module materialization
  llm/             model clients (__init__ holds the provider factory)
    base.py            Reply contract
    claude.py          Anthropic: streaming, adaptive thinking, prompt caching
    gemini.py          preserves the thoughtSignature round trip
    deepseek.py
    rest.py            the part shared by the two standard-library HTTP backends
lean/              Lean 4 project (Mathlib + generated AFTD/Kb/*.lean)
platform/          contents of the public repository aftd-platform: web/ (site generator), .github/ (forms, workflows), README, programme
scripts/           board.py (results board), dag_page.py (dependency graph), snapshot.py (site snapshot), publish.py (publish to the public repository)
tests/
  test_curriculum.py  domain layer (seconds, no Lean / API key needed)
  test_pipeline.py    end-to-end connectivity (scripted LLM + real Lean, no API key needed)
  test_roundtrip.py   the round-trip gate and the paper corpus (seconds, no Lean / API key needed)
  test_board.py       the results board's funding attribution accounting (seconds, no Lean / API key needed)
  test_interpreter.py the interpreter's grounding checks, feedback rounds, and invalidation (seconds, no Lean / API key needed)
  test_weekly.py      weekly report: material collection, mechanical checks, provenance labels, review, send-back and rewrite, publishing and the trigger in the daily loop (seconds)
  test_publish.py     publishing to the public repository: sync, deleting old modules, cases where publishing is refused, commit messages (seconds)
  test_deepseek_messages.py  the DeepSeek adapter answers every tool call in order (seconds, no network needed)
  test_lean_options.py       the REPL and `lake build` use the same set of Lean options
  test_offline_gate.py       one that the REPL passes but `lake build` fails does not count as proved
  test_open_problem.py       open problems are parked rather than rejected, and leave the proving queue
  test_scout.py              daily paper reading: fetch parsing, quotation checking, list status, links to the Proposer
  test_daily.py              daily loop: topic selection, proving order and budget, news entries, commit lock, Manager rejection rules
  test_replay_order.py       the REPL replay log grows only at the tail
  test_used_nodes.py         dependency edges are read from the proof text (including dotted names)
  every test is a standalone script: `python3 tests/test_xxx.py`
papers/            paper corpus (contents are not in git, see papers/README.md)
```

## Known limitations

* **The foundations in Mathlib differ greatly in thickness across domains.** The foundations of probability and statistics and of logic are solid (`Mathlib/Probability/`,
  `Mathlib/MeasureTheory/`, `Mathlib/ModelTheory/`, `Mathlib/SetTheory/`);
  in TCS the computability part is decent but complexity classes are almost blank; game theory has essentially no solution concepts;
  physics has analytic foundations (inner product spaces, the spectral theorem, ODEs, measure theory, ergodic theory) but no physics itself:
  Lagrangian/Hamiltonian mechanics, Minkowski spacetime, Maxwell's equations, and ensembles all have to be built from scratch.
  Where the foundation is thin, the system first builds definitions itself, so the Manager's review of **definitions** is the most important link in the whole pipeline.
* **Faithfulness of formalization is still not a theorem.** Lean can guarantee that "this proof proves this signature", but not that
  "this signature is the theorem you meant to state". The system mitigates this with five lines of defense: literature anchoring and `source` citations,
  the round-trip check (blind back-translation + semantic comparison), sanity lemmas for definitions, Manager triage,
  and storing informal and formal side by side to ease manual spot checks. The two-way round-trip catches quantifiers, direction, hypotheses,
  domain, strength of bounds, vacuity, and "a caption vague enough to be formalized in two ways"; this last one
  is precisely the reason the reverse direction (English → Lean) exists, and one-way back-translation is blind to it. The remaining hole: the Lean mutual-derivation
  probe hits only on shallow statements, and on deep statements both directions degrade to **the model making the judgment**, so periodic
  `python3 -m aftd audit` plus manual spot checks remains necessary.
* **The cost is real.** One prove attempt takes at most 60 rounds of tool calls. Start with small runs using `--cost` / `-n`,
  look at the token consumption with `python3 -m aftd status`, and only then scale up.
* The first `import Mathlib` takes 90 seconds per worker; startup slows correspondingly when `workers` is raised.
