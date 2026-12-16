# AFTD — Auto-Formalizing Theoretical Domains

English | [中文](README.zh-CN.md)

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
hours. See the section "The daily loop".

---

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

---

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

---

## Installation

```bash
# 1) Lean 4 + Mathlib + REPL (the first time downloads ~5GB of Mathlib olean cache, about 10–20 minutes)
bash scripts/setup_lean.sh

# 2) Python
pip install -r requirements.txt

# 3) Credentials (pick one per provider)
export ANTHROPIC_API_KEY=sk-ant-...        # provider = "anthropic" (default)
#   or `ant auth login` (the SDK automatically reads the profile under ~/.config/anthropic)
export GEMINI_API_KEY=...                  # provider = "gemini"
#   or put the key in api_keys/gemini_api.txt (path given by gemini_key_file)

# 4) Initialize the database and warm up the REPL
python3 -m aftd init --warm
```

## Running

```bash
# Run indefinitely, stop gracefully with Ctrl-C (state is in SQLite, can be resumed at any time)
python3 -m aftd run

# Choose domains (by default only tcs runs)
python3 -m aftd run --domain optimization
python3 -m aftd run --domain tcs,probability_statistics
python3 -m aftd run --domain all

# With a budget
python3 -m aftd run --hours 8 --cost 50
python3 -m aftd run -n 20 --topic automata

# Observe
python3 -m aftd domains -v                # all domains / topics and their progress
python3 -m aftd status --domain all       # per-topic coverage + token usage
python3 -m aftd nodes --status stuck -v   # stuck nodes
python3 -m aftd show halting_undecidable  # a single node (including its proof)
python3 -m aftd events -n 60              # recent agent activity

# Literature corpus
python3 -m aftd papers refs --topic np_completeness   # what to read for this topic
python3 -m aftd papers add 2301.04246 --subdir tcs    # fetch an arXiv paper into the corpus
python3 -m aftd papers list

# Daily research loop: read papers → pose questions and turn them into Lean → prove → explain → update the website (see the section "The daily loop")
python3 -m aftd daily
python3 -m aftd daily --no-publish           # no commit, no website update
python3 -m aftd daily --phase read           # by phase: read / prove / publish / report
python3 -m aftd add spec.json --daily        # statements/proofs written externally, entered after the Lean check
python3 -m aftd import spec.json --estimate  # Lean proofs written by others: estimate first (no Lean is run)
python3 -m aftd import spec.json             # then compile locally, entered only if it passes (see "Lean proofs written by others")
python3 -m aftd scout                        # read papers only: arXiv of the last few days + conference papers
python3 -m aftd scout --arxiv 2610.01024     # read only the specified paper
python3 -m aftd problems                     # open problem list
python3 -m aftd problems show OP-4

# Long-term memory: what was tried, what failed, what was computed (more than the knowledge base)
python3 -m aftd memory search "pumping"       # verdicts + attempts + experiments
python3 -m aftd memory show some_node --trail # all records of a statement, including candidate proofs and tool calls
python3 -m aftd memory unblock some_node --reason "..."
python3 -m aftd memory backfill               # backfill the history of an existing database into memory (repeatable)
python3 -m aftd add spec.json --override-memory "why this time is different"

# Faithfulness spot check: Lean read back into natural language, English re-formalized into Lean, the two compared
python3 -m aftd audit --domain tcs --write
python3 -m aftd audit --name halting_undecidable -v --lean

# Explain the proofs in plain language (see the section "The interpreter")
python3 -m aftd interpret --name self_halting_problem_undecidable
python3 -m aftd interpret --domain tcs --write --lang 简体中文
# Run Lean only, no model calls: fill in the goals before and after each tactic of every theorem (used by the website's proof stepper)
python3 -m aftd trace --dry-run             # see what needs filling
python3 -m aftd trace --workers 3           # interruptible and resumable; --retry-failed retries failures

# Export
python3 -m aftd export --out export/kb.md
python3 scripts/board.py --out board.html # results board (with acknowledgments), see the next section
python3 scripts/publish.py                # publish to the public repository aftd-platform, see "Public site and community questions"
python3 scripts/dag_page.py --out dag.html
python3 -m aftd graph --out kb.dot && dot -Tsvg kb.dot -o kb.svg
python3 -m aftd verify                    # full offline re-verification with lake build (slow)
```

## Lean proofs written by others

`aftd import` moves Lean proofs from other people's repositories into the knowledge base: **the source is pinned to a commit,
recompiled locally, and only counts if it passes** (`aftd/kb/lean_import.py`). Like `aftd add`, the spec is a JSON
list, with a few extra fields per entry saying where this Lean comes from:

```json
[{"name": "imo1964_p1b", "kind": "theorem", "topic": "elementary_number_theory",
  "statement": "theorem imo1964_p1b (n : ℕ) : ¬ 7 ∣ (2^n + 1)",
  "proof": ":= by ...",
  "informal": "...", "provenance": "literature", "source": "IMO 1964, Problem 1(b)",
  "repo": "https://github.com/dwrensha/compfiles",
  "commit": "47b19bbfe5f38dc49379a6b53008d2909c4d71c5",
  "path": "Compfiles/Imo1964P1.lean",
  "from": "Imo1964P1.imo1964_p1b"}]
```

* **Provenance is checked by code, not by declaration.** The commit must be a full 40-character hash (branches and tags move).
  By name (`from` gives the original name, and may be `{our name: original name}` to cover helpers), the code
  finds each declaration to be compiled in the cited file, strips comments and formatting, and compares them one by one: **verbatim** (unchanged),
  **adapted** (changed in order to compile here; the diff is saved and can be expanded on the website), **added** (written
  here, absent from the original file). The main declaration must be found in the original file, otherwise it is not an import.
* **Authors and license.** The author is taken from the `Authors:` in the file header, and the license from the `LICENSE` of that commit
  (if the spec states one, it must agree with `LICENSE`). Modules are published to a public repository, so only permissive licenses are accepted
  (Apache-2.0, MIT, BSD, ISC, CC0, Unlicense, CC-BY-4.0); others need
  `--license-note "why this is allowed"`, with the reason recorded. The copyright lines are written verbatim into the module header.
* **The provenance label is unchanged, with an extra layer "who wrote the Lean".** `provenance` still says whose result it is (default
  `literature`, and `source` defaults to that repository); imported material cannot be labeled `original`.
  `meta["lean_from"]` records the repository, commit, file, author, copyright, license, the other side's toolchain,
  the Lean/Mathlib we compiled with, and the comparison result of every declaration. The Provenance line in the module header and the website
  (the "imported Lean" badge, the "Lean proof" line on the result page, each declaration linking to its line in the original file)
  all state these.
* **Read-only, never executed.** The cited files are data: elaborating Lean can run code, so imports containing `#eval`,
  `run_cmd`, `initialize`, `elab`/`macro`/`syntax`, `@[extern]`, `IO`, or `unsafe` are
  rejected before Lean sees them. The other side's project is never built; only the declarations we moved over are compiled.
* **Compute budget.** Over-budget ones are rejected before Lean is run: more than `import_max_lines` (2000) non-empty lines,
  or a `set_option maxHeartbeats` above `import_max_heartbeats` (4000000; 0 = unlimited,
  always rejected). Elaboration is limited to `import_check_timeout` (600s), and the offline `lake build` to
  `offline_gate_timeout`. `--estimate` only does fetching the files, comparison, license, and budget, without touching Lean;
  use it first to look over what would be compiled.
* **It is still the same gate.** The whole block is first compiled in the REPL (including `#print axioms`), and only if it passes is it entered,
  with no trace left if it fails; then the module is built offline with `lake build` as usual, and only if that passes is it recorded as proved. **Only what passes our
  own `lake build` is entered**: the REPL has the whole knowledge base loaded, while building a module alone has only its
  dependencies, so there are cases where the REPL passes and `lake build` does not (for example `open`ing a namespace that is not in the dependencies).
  Such an imported entry, theorem or definition alike, leaves nothing behind, and the name is not retired; fix the spec and rerun.
  (A statement that was already in the library before the import is the exception: it stays, `lean_from` is removed, it is assigned to claude,
  and no never-compiled proof is hung there in someone else's name.) Others' proofs are often written for a different Mathlib and must be changed before they compile:
  change them in the spec, and the diff is automatically recorded and made public.

* **File context is written out and does not count as a change.** A declaration in the original file depends on the
  `open`, `variable`, `include`, `set_option`, local notation, etc. in effect at its position. On import, these commands are written verbatim in front of the declaration
  as `cmd in` prefixes (the spec's `context` field lists them), Lean handles them under the same
  rules, the comparison strips only these prefixes, and each one must actually appear in the original file; writing the namespace into the
  name, dropping `private` (each node is a separate module), and giving an anonymous instance the
  name Lean assigns it (`from` points to the original place with `"@path:line"`) likewise do not count as changes. Any other difference is recorded as
  adapted. A file-level `set_option maxHeartbeats 0` (unlimited) is not copied. Three more cases do not count as changes either:
  a relative `open X` written inside `namespace A` in the original file is written as the `open A.X` it actually opens; the other project's
  own `autoImplicit` / `relaxedAutoImplicit` (on by default in Lean, off in our lakefile),
  after checking the other side's lakefile, are written out as `set_option … in`; a global `attribute [instance] …`
  is not context for later declarations but goes into the same module as the declaration it decorates (with the full name), and anything that imports
  this module gets it, just as importing that file does in the original project; this line is also recorded separately, linking to the original file.

Unit tests are in `tests/test_lean_import.py` (seconds, no Lean needed, no network).

### Importing from TCSlib

[TCSlib](https://github.com/Shilun-Allan-Li/tcslib) (Apache-2.0) ships a per-declaration dependency graph
`dep_graph.json` computed by Lean. `scripts/tcslib_spec.py` uses it to take out the whole dependency closure of the specified results,
and in dependency order generates one `aftd import` entry per declaration (context prefixes, `depends_on`, topic,
provenance; the requested results and all definitions are labeled `literature`, the rest `lemma`; informal statements are taken from TCSlib's own
dataset). When a file has no `Authors:` line, the author is taken to be the git committers of that file up to this commit (names
only, noting that they come from git history). The dependency graph comes from `.ilean`, which occasionally attributes a reference to the wrong declaration; the script keeps only the
dependencies Lean could permit (earlier in the same file, or in an imported module).

```bash
git clone https://github.com/Shilun-Allan-Li/tcslib ~/src/tcslib     # treated as data only
python3 scripts/tcslib_spec.py ~/src/tcslib names.txt -o tcslib.json  # names.txt: one Lean name per line
python3 -m aftd import tcslib.json --estimate                        # no Lean is run
python3 -m aftd import tcslib.json                                   # compile and enter
```

Each entry in the spec can be given `"clone": "~/src/tcslib"` to read files from a local clone without accessing GitHub.
Entries already in the knowledge base are skipped on rerun, so after a failure just fix the spec and rerun.

## Results board and acknowledgments

`scripts/board.py` renders all **machine-verified** declarations into one self-contained HTML page: grouped by
domain → topic, searchable, filterable by theorem/definition/funder, and each entry can be expanded to show the
Lean source and the result of `#print axioms`. This is the version for "people who do not read Lean line by line"
(`aftd export` is the same content as Markdown, and `scripts/dag_page.py` is the dependency graph).

```bash
python3 scripts/board.py --out board.html
```

Who paid is recorded in `funding.json` (copy `funding.example.json`; `at` is the date the money arrived):

```json
{"currency": "USD",
 "grants": [{"funder": "Ada Lovelace", "amount_usd": 120,
             "at": "2026-09-05", "url": "", "note": "seed grant"}]}
```

Attribution is not a guess, it is a **chronological drawdown**: every API call is charged to "the earliest grant that
had already arrived and still has a balance" at that time; calls made before the first grant, or after all grants
are spent, count as unfunded. A declaration is attributed to **whoever paid for its window**, where the window
ends at the moment Lean accepts it, so the cost of proposals, failed attempts, and round-trip checks all count, not
just the final successful proof. Each result on the page therefore carries the funder's name, and the **acknowledgments** at the bottom
list every funder, the amount, how much of their money was actually spent, and how many results are credited to them.
When `funding.json` is empty the whole acknowledgments block does not appear, and the page works as usual.

The unit tests that audit this accounting are in `tests/test_board.py` (seconds, no Lean / API key needed).

## Public site and community questions

Everything public lives in a separate public repository **[rainwangphy/aftd-platform](https://github.com/rainwangphy/aftd-platform)**,
and the website is at <https://rainwangphy.github.io/aftd-platform/> (GitHub Pages, English): the home page, all
results, **a permanent page per declaration** (statement, proof, dependencies/dependents, `#print axioms`, the community
questions it answers, challenges against it), the community questions page, and the submission guide. People submit questions via **GitHub Issue forms**
(`problem`) or challenge a result (`verdict`), and discussion happens publicly in Issues / Discussions.
The agent implementation exists only in this repository and is not public.

**The public repository is a product of this repository and is never edited by hand.** Its contents all come from here:

| This repository | Public repository |
|---|---|
| `platform/**` (website, forms, workflows, README, programme) | repository root |
| `lean/` lakefile, toolchain, manifest, `AFTD.lean`, `Prelude.lean`, `AFTD/Kb/**` | `lean/` |
| database → `scripts/snapshot.py` | `web/data/kb.json.gz` |

Publishing takes one command:

```bash
python3 scripts/publish.py            # sync + check + commit in ../aftd-platform
git -C ../aftd-platform push          # publish: after the push, CI builds and deploys the site
python3 scripts/publish.py --push     # both steps in one
python3 scripts/publish.py --no-commit  # sync and check only, leaving you to look at the diff
```

Before committing it first runs what the public repository's own CI would run, and does not commit if anything fails: every declaration has a
Lean module, every module is imported by `AFTD.lean` (modules not imported are not checked by `lake build` at all),
every import exists, and `tests/test_web.py` and the site build both pass. Modules deleted/renamed locally are also deleted in the public
repository; other files added by hand in the public repository (LICENSE, CNAME) are left alone. The commit message is generated from the difference between the old and new
snapshots (which declarations were added, grouped by domain), so the public repository's history is a record of what each run added.
Publishing is refused when the public repository has uncommitted changes (`--force` overrides).

To change the website, change `platform/` and then publish. Local preview:

```bash
python3 scripts/snapshot.py                        # -> platform/web/data/kb.json (not committed)
python3 platform/web/build.py --out _site && python3 -m http.server 8765 --directory _site
```

**News.** The News section on the home page (`#news`, not occupying its own navigation entry; the latest 4 entries are expanded and earlier ones are folded under
"Earlier news") is generated from the hand-written `platform/web/news.json`, and is used to announce newly launched features (`"kind": "launch"`) and newly proved
statements (`"kind": "proof"`). Adding an entry means adding an object to `entries`, then publishing as usual:

```json
{"date": "2026-10-02", "kind": "proof", "title": "Catch-Up on {1, …, 11} is a draw",
 "body": "First paragraph.\n\nSecond paragraph, `backticks` are set as code.",
 "declarations": ["catch_up_value_icc_eleven"],
 "links": [{"label": "Open the Knowledgebase", "href": "knowledgebase/"}]}
```

A `proof` entry must list the declarations it announces, and each must be a Lean-verified theorem in the snapshot (axioms clean),
otherwise the build fails outright and publish does not commit: anything that has not passed Lean cannot be called proved in News. `links` is optional,
and an `href` without a protocol is relative to the site root. Entries on the same day are ordered as in the file.

**Moderation is by labels.** A new submission has only the `problem` label, and the website **only counts it and does not show its content** (every attempt
costs tokens, and it does not endorse unreviewed text). Once a maintainer adds `accepted`, it appears on the Problems page;
`declined` / `duplicate`, or closing as "not planned", puts it under Declined. After that the status is
determined by the knowledge base: a node whose `meta["problem"]` equals the issue number counts as a declaration answering it: all proved gives
**Proved**, any stuck gives **Needs help**, otherwise **In progress**. For now the link has to be written by hand:

```bash
sqlite3 state/kb.sqlite3 "UPDATE nodes SET meta=json_set(meta,'$.problem',12) WHERE name='foo'"
```

**Security.** Nothing in an Issue is trusted: `build.py` escapes everything; the workflows never splice issue content into
`run:`; Lean supplied by a submitter is shown only as reference text and is **never elaborated directly** (Lean can execute code
during elaboration: `#eval`, `run_cmd`, `initialize`).

**One-time setup of the public repository**: set it to Public; Settings → Pages → Source choose **GitHub Actions**;
create the labels `problem`, `verdict`, `accepted`, `declined`; enable Discussions.

`platform/web/` uses only the standard library, and the public repository's CI does not install aftd. Tests: `platform/tests/test_web.py`
(forms consistent with the parser, status determination, escaping, unreviewed content not leaking; the public CI runs it before every deployment)
and `tests/test_publish.py` (sync, deleting old modules, the various cases where publishing is refused, commit messages).

## The interpreter: explaining Lean proofs in plain language

Lean makes results verifiable, but Lean proofs are written for Lean. `obtain ⟨c, e⟩ :=
Nat.Partrec.Code.fixed_point₂ hf` is a diagonal argument to those who know, and just a string of symbols to everyone else.
The round-trip check already says in natural language **what** each theorem asserts; the interpreter says **why it holds**:
first a paragraph of "proof idea", then step by step, with each step right next to the lines of Lean it corresponds to.

```bash
python3 -m aftd interpret --name self_halting_problem_undecidable   # look at one
python3 -m aftd interpret --domain tcs --write                      # a batch, written back to meta
python3 -m aftd interpret --topic automata --write --lang 简体中文  # another language
python3 -m aftd interpret --all --write --out export/proofs.md      # rewrite everything and export
```

After writing back, `aftd export` and `scripts/board.py` add a collapsible
"The proof, explained" block under each theorem.

The per-tactic trace reported by Lean during interpretation (the goals before and after each tactic) is also stored, in the database's
`traces` table (not in `nodes.meta`), and at snapshot time each theorem is written to `web/data/traces/<name>.json`.
The website's theorem page uses this as a proof stepper: click a tactic line, and beside it are shown the hypotheses and goal Lean had at that point,
and ←/→ step forward and back, like Lean's infoview, with no model needed. For theorems not yet interpreted,
use `aftd trace` to fill them in (runs only Lean).

**It is not a verifier.** The proof is verified by Lean; the explanation is only a reading aid, and every place it is shown says so.
Precisely because it is the only output in the whole system that is not machine-checked, three things are done to make errors as unlikely as possible and,
when they occur, detectable:

* **Grounded in what Lean actually sees.** By default the REPL is warmed up (about 90s) and the REPL's
  `allTactics` re-elaborates the proof, giving **the hypotheses and goal before every tactic executes**;
  every library lemma used in the proof is `#check`ed once, so the model reads the lemma's **real type** rather than
  guessing from its name. `--no-lean` skips this step and opens in seconds, but then the model can only imagine the intermediate states, and the output says so.
* **Mechanical checks, not model checks.** The explanation is structured (idea + several steps, each step citing a line range and the
  lemmas used), so it can be checked directly: the cited lines must exist, the steps must follow source order, **every tactic
  must be covered by some step**, and **every lemma mentioned must actually appear in the source** (a lemma not in the proof
  is a sign of a fabricated argument). This check lives in its terminating tool `submit_interpretation`, just as the Prover's `submit_proof` runs Lean: if it fails, the submission is rejected and the problems
  are returned as the tool result, the agent revises and resubmits, at most `interpreter_max_rounds` times; one that still fails is stored together with the list of problems and marked
  FLAG, and is never quietly let through. When Lean is attached it also has `lean_check`, so when the given goal states and lemma types are not
  enough it can look things up itself instead of guessing.
* **Bound to the source.** A stored explanation carries the hash of the Lean source; once a node is renamed or re-proved the explanation becomes invalid
  and is not shown as the explanation of the current proof.

Configuration (when `interpreter` is not given, the `verifier` model is used, so old configs need no change):

```json
{
  "interpreter": {"model": "claude-opus-5", "effort": "medium", "max_tokens": 16000},
  "interpreter_language": "English",
  "interpreter_max_rounds": 2,
  "interpreter_max_turns": 8
}
```

Only theorems are explained: a definition has no argument to tell, and its meaning is the passage read back by the round-trip check. Unit tests are in
`tests/test_interpreter.py` (seconds, no Lean / API key needed).

### Weekly report: what Lean accepted this week

Per-item explanations say how one proof goes; a reader who comes once a week wants another view, and has only about ten minutes:
which problems were solved this week, in which areas, from which papers, and what is still open. Another kind of reader arrives from a
link someone shared: with only two minutes, and no knowledge of any field's terminology. This is the interpreter's weekly report
(`aftd/agents/weekly.py`), laid out in layers so a reader can stop at any layer (`format: 3`):

* **One-minute version**: a summary paragraph + a scoreboard counted by verdict + 3–5 highlights, each with a verdict label and one sentence in
  **plain words** (`plain`) + numbers computed by code;
* **The week's story** (`lead`): pick one highlight (not a formalization) and tell it to a layperson in two to four paragraphs, with a small table when the material gives a concrete
  example (every number must be in the material);
* the title, summary, story, and every `plain` may contain **not a single abbreviation**, since these are the parts that get forwarded;
* **Overview table**: grouped by area, one row per result: title, verdict (Proved / Disproved / Partial /
  New result / Formalized), paper;
* **Cards by area**: one sentence per area on "what changed this week", and one card per result: one plain sentence,
  **Before / Now two columns** (what the situation was, what is now known; for a formalization it reads "What is checked",
  with credit going to the paper), why it matters, the idea; linking to arXiv and the Lean theorem, with helper theorems folded below;
* **Still-open problems** and a **glossary**. The full text (excluding the glossary) is at most 2800 words, and the page shows two reading times, for the short version and the full text.
* **Sharing**: the whole report, the story, and every result have a share button (on a phone it opens the system share sheet; on a computer it copies
  "one sentence + link"); each result's anchor is taken from the main theorem name (`#r-<main>`) and does not change on regeneration.
* **Chinese version** (`weekly_chinese`, on by default): after the English passes all checks, another call translates the short layers
  (title, summary, story, each result's title and plain sentence, still-open problems) into Chinese, on a separate page
  `weekly/<week>/zh/`, with each item linking back to the English card and the Lean. The translation also passes mechanical checks: every result is present in order,
  numbers may only be those that appear in the English (the table in the story is checked cell by cell), arXiv numbers, no personal names or "et al.", no
  "breakthrough / first", abbreviations only those defined in the English version, and word limits. A translation that does not pass is not accepted, and the English is published as usual.

```bash
python3 -m aftd interpret --week                     # the week containing yesterday (run on Monday = the week that just ended), print only
python3 -m aftd interpret --week 2026-W40 --write    # publish: one page weekly/2026-W40/ on the website + one News entry
python3 -m aftd interpret --week 2026-10-01 --out export/weekly.md --lang 简体中文
```

The same standard as per-item explanations: the material is collected by code, the model only writes, and what it writes is checked before it is kept:

* **Material**: theorems whose first `node_proved` falls in this week and whose axioms are all trusted, grouped by source paper, with the
  English statement, the proof idea the interpreter already has, the **provenance label** (original / erratum / literature /
  lemma, see `aftd/kb/provenance.py`), and citations; this week's News announcements; the statements proposed this week but not yet proved,
  and newly listed open problems.
* **Mechanical checks** (terminating tool `submit_weekly_report`; on failure it is sent back with all the reasons):
  - each field has a word limit, the full text is ≤ 2000 words, results ≤ 24, highlights 1–5;
  - a result comes from exactly one paper; each result's theorems must all have been accepted by Lean this week, and the main theorem cannot be a helper lemma;
  - **the verdict follows the provenance label**: if the main theorem is literature (a formalization), it can only be labeled Formalized and cannot be a highlight;
    erratum can only be labeled Disproved;
  - the body may not contain backticks, Markdown, or unsupported words like "major / breakthrough / the first …";
  - the full name of an author of a cited paper or "et al." may not appear;
  - **no fabrication**: arXiv numbers, citations such as "Theorem 4.1 / Section 5", fractions, decimals, and numbers of two or more digits
    (including spelled-out ones like "twenty-one") must all appear in the material (a "Thm 7" in the material counts as "Theorem 7");
  - abbreviations: common ones (EF1, EFX, MMS, PROP1, PJR+, OPT, etc., see `TERMS`) use the definitions written in code,
    overriding the model's; other abbreviations must be in the glossary, and their expansion must be the exact wording of the material; an expansion the model made up from the letters
    (including phrases in the body whose initial letters spell the abbreviation) is always sent back.
* **Review**: after the mechanical checks pass, another model call checks each card against the material for verdict label, direction, and numbers;
  any problem it raises must come with the **original sentence** from the material, a problem that cannot quote one is void, and one that can is sent back to the writer.
* At most `weekly_max_rounds` (5) rounds; one that still fails is marked FLAG and `--write` refuses to publish it; `weekly_review`
  can turn off the review.
* **The site also gates it**: the report is stored at `platform/web/weekly/<week>.json` (`format: 3`, the old 2 can also be read),
  and `build.py` generates one page per week (plus a `zh/` page when a Chinese version exists); the build fails if a named declaration is not a Lean-verified theorem,
  the verdict label is unrecognized, the format version is wrong, or the number of items in the Chinese version does not match the English.

The weekly report is a separate step after daily (`aftd daily --phase weekly`, which `scripts/daily.sh` runs after `explain`):
once the daily publish and explanations for Sunday are done, the report for that week (Monday to Sunday) is written, committed separately,
and the website updated separately; on the last day of a month the monthly report for that month is written likewise. Setting `weekly_report` / `monthly_report` to false
disables writing them. An existing one is not rewritten; a failing weekly report does not affect that day's publish. Unit tests are in `tests/test_weekly.py`.

### Research blog (`aftd/agents/blog.py`)

Each research-level result (as judged by `aftd/kb/research.py`: solving / refuting an open problem, answering a question posed here, an erratum,
or a partial result with a recorded `advance`) merits a short-paper-style article, placed under **Research Blogs** to the right of the site's Knowledgebase:
abstract, introduction (which paper the problem comes from, what is known), main result (the site pulls the main theorem's Lean statement
from the knowledge base), proof idea, discussion, references.

* **Stories**: research-level results first proved in the last `blog_days` (default 7) days, grouped by open-problem entry, otherwise by paper,
  otherwise by the theorem itself, one post per group; the material is collected by code (English statement, Lean statement, the research-level rationale, the interpreter's
  proof idea, the lemmas depended on, the original text of the entry, the paper title).
* **Drafting**: after the explain step each day, the interpreter's model drafts; `submit_post` does mechanical checks (every section non-empty and
  within the word limit, names in backticks must be in the material, arXiv numbers must be in the material, no author names or "et al.",
  no "breakthrough / first"), and then a second call reads it against the material, sending back any problem for which it can give a quotation from the source.
* **Review**: drafts are in `state/blog/<slug>.json` and are not on the website. CC reviews them each day after step 1
  (`scripts/daily_claude_blog.md`): edit the text in the JSON, and `aftd blog approve` re-checks and writes to
  `platform/web/blog/`, going live at the 20:00 publish; ones not worth it get `aftd blog drop --why`.
  With `claude_code: false`, drafts that pass the checks are approved directly.

```bash
python3 -m aftd blog list                # drafts awaiting review
python3 -m aftd blog show SLUG           # one post, as Markdown, with the file to edit
python3 -m aftd blog approve SLUG        # check again, put it in the website directory
python3 -m aftd blog drop SLUG --why "…"
python3 -m aftd blog draft --days 7      # draft manually (normally done by the explain step)
```

## The daily loop: read papers → Lean → prove → explain → website

`aftd daily` (`aftd/daily.py`) is one day's research loop, with each agent doing the part it does in the main loop:

1. **Read**: the Proposer's scout reads the day's new papers and records open problems in the list (see the next section).
2. **Turn into Lean**: the Proposer picks the most promising not-yet-formalized `daily_formalize` entries from the list
   (by tractability × interest) and writes each one as Lean: **the problem itself** (`open_problem_role:
   statement`; if the evidence says it is false, write the counter-statement `negation`), plus 1–4 **partial results that can be proved right now**
   (small cases, special cases, one direction), linked with `depends_on`. As usual they pass the Lean type check, the naming rules, and the
   two-way round-trip check. If a faithful formalization really cannot be written, the Proposer calls `report_unformalizable` to say what is missing,
   and this entry is not attempted again; entries where two attempts both left no main statement are not attempted again either. In addition, as in `aftd run`, the Proposer
   **starts from the existing knowledge base** and proposes `daily_kb_proposals` batches of new statements (generalizations, converses, the next
   case). Statements that are not proved still enter the knowledge base, just marked as unproved.

   **One queue, two hands**: the open problems and paper results on the list are the same queue of items awaiting a statement.
   Claude Code (daily step 2) picks first, running `aftd problems stating start|done` at the start and end;
   the daemon's formalize lane (`formalize_lane`, the main lane's model, capped by `formalize_cost_usd`) waits
   while CC is picking, and afterwards takes only the items CC has already looked at and not written: for open problems it writes only the statement (and provable
   partials), for paper results it writes the statement, with the paper's proof idea serving as the prover's plan. Both sides write the same links and pass the same
   checks; the node's `origin` says who wrote it, and the daily report lists separately how many CC and the agents each wrote. The main lane therefore only proves.

   **New questions**: the Proposer poses questions starting from the knowledge base, and those the Referee approves go into candidates (`aftd candidates`),
   which CC reviews in step 3: adopted ones go into the open problem list (and are then written as Lean by the queue above), unwanted ones are discarded with a stated reason.

   **Without CC**: with `claude_code: false` the agents do everything: the formalize lane does not wait for CC, questions the Referee approves
   go straight into the list, all proofs CC held are handed back to the agents, and `scripts/daily_cc.sh` does nothing.
3. **Manager review**: new declarations first pass triage, and unfaithful, trivial, or duplicate ones are rejected before any proving effort is spent (for a **fresh**
   formalization of a list problem the Manager may reject; an open problem marked by a maintainer can still only be parked).
4. **Prove**: the Prover picks statements to prove from the **whole ready queue**: those proposed today first, the rest in the scheduler's order
   (ordinary statements before open problems, fewer failures first, higher interest first), and when stuck hands off to the Manager to split into lemmas as usual.
   **Only what Lean accepts is marked proved**; what is not proved stays in the knowledge base marked as unproved (on the website's Knowledgebase page
   shown as dashed cards with "not yet proved", and filterable with "Not yet proved"), and work continues afterwards. Reading papers and posing
   statements use at most `daily_formalize_share` (0.4) of the day's budget, and the rest is left for proving and explaining.
5. **Explain**: the Interpreter writes an explanation for each theorem proved today (stored in `meta.interpretation`, shown on the website).
6. **Publish**: write one `daily` news entry for the day into `platform/web/news.json` (what was proved, what is still open,
   which papers it came from; declarations listed as proved must be Lean-verified, otherwise the site build fails), commit only **the files this
   run produced** (new Lean modules, news, the list; `AFTD.lean` only if all the modules it imports are already in the knowledge base),
   push to master, then `scripts/publish.py --push` updates the website.

**Division of labor by capability: the resident daemon and the frontier agents.** On the server a day is not one run but several resident processes
(`aftd/daemon.py`, cron runs `aftd daemon ensure` every 5 minutes), each a lane:

| lane | What it does |
|---|---|
| gemini | The cheap-model Prover proves one after another from the ready queue, and the Manager splits what it cannot prove; if splitting does not help, it goes to the frontier agents' inbox |
| deepseek | Proves likewise, with deepseek-flash, runs only during DeepSeek's off-peak pricing hours, with its own budget cap |
| formalize | Writes the open problem list and paper results as Lean statements; what it cannot write goes to the inbox |
| scheduler | Keeps only the clock, calls no model and runs no Lean: reads papers once a day at 10:30 (`read_at`), opens frontier-agent sessions every half hour (`scripts/inbox_cc.sh`), and publishes at 20:00 (news, commit, push, website, explanations; plus the weekly report on Sundays) |

Each lane has a daily spending cap (`daemon_cost_usd` etc., recorded on disk and not reset by a restart), and runs at the lowest priority on the
`daemon_cores` cores that are idlest on the machine. Work after 20:00 counts toward the next day; each lane restarts with that day's code after finishing the item in hand.

**The frontier agents' inbox (`aftd/kb/inbox.py`).** What the agents cannot do (entries for which two attempts did not produce a faithful statement,
statements still unprovable after splitting, new questions approved by the Referee, blogs awaiting review, the day's research threads and question posing) is each an item in the inbox,
with what the agents tried and why it was handed up. `scripts/inbox_cc.sh` opens sessions every half hour, at most `cc_parallel`
at once, with the k-th slot using the k-th agent in `cc_agents`:

- **Claude Code** (`claude -p`) does everything in the inbox during `cc_hours` (11:30–19:30), and only urgent items at other times;
- **Codex** (`codex exec`, model `codex_model`, effort `codex_effort`) has its own quota and works per `codex_hours`
  (all day by default). It runs in Codex's workspace-write sandbox (network on, Lean's IR directory writable),
  with operations outside the sandbox handed to Codex's automatic review (`--approve-for-me`); `.codex/rules/frontier.rules`
  forbids force push, history rewriting, `rm -r`, `kill`, `sudo`, and the publish step.

A session takes items one by one with `aftd inbox next` (urgent first, the rest by value), marks them `done` when finished, and when it cannot do one it
`return`s it with the reason (proof problems go back to the agents, and after 14 days are retried together with those the agents gave up on). If the code is broken, fix it, run the tests, and
commit it separately to master. When an agent reaches its quota limit, only that agent is stopped for an hour. What it adds to the knowledge base is recorded as
`operator:claude` or `operator:codex`.

**The deep queue (Codex only).** A paper's own open conjectures, and the case it leaves behind, are out of reach of the agents and are
parked as soon as stated; previously they never got a single proof attempt. Now they go into the inbox as `deep` items (`aftd inbox deepen` tops up
`codex_deep_open` entries, ranked by value × tractability), taken only by Codex, ahead of its other items. Each gets up to
`codex_deep_minutes` (180) minutes at a time (Codex's session itself is `codex_session_minutes`, 300 minutes),
and the rules are in `scripts/codex_deep.md`: first read what is known and earlier attempts, compute small cases and look for counterexamples, split into lemmas (easy ones are handed to
the agents' lanes to prove in parallel), and newly proved cases become results of their own. If it cannot finish it `return`s with the route and the sticking point written down, and the statement
stays parked; at most `codex_deep_sessions` (3) times for the same item, `codex_deep_retry_days` (3) days apart, with the next one continuing from
the previous one's notes. Unit tests: `tests/test_deep.py`.

**Offline builds are merged.** A proof only counts once its module passes `lake build`, and every freshly started `lean` has to
load Mathlib (several minutes on this machine). All lanes share one build lock, so the modules waiting for the lock are built together: the one that gets
the lock runs a single `lake build` on all the modules in the queue, and lake compiles in parallel (one module takes 243 seconds, three together 205 seconds),
and if the whole batch fails they are built one by one, each module's verdict counting only for itself (`LeanEnv.lake_build_batched`).

Without frontier agents (`claude_code: false`) the agents do everything: nothing is handed up, and questions the Referee approves are
adopted directly. Without the daemon, `scripts/daily.sh` runs a day in steps the old way (`--step read|prove|publish|…`),
and `scripts/daily_cc.sh` lets one Claude Code session drive those steps. Unit tests: `tests/test_daily.py`,
`tests/test_daemon.py`, `tests/test_inbox.py`.

**Research threads (`aftd/kb/threads.py`).** There are new papers every day, and a hard problem that needs several days, once written as Lean and left to a frontier agent,
is pushed out by new papers the next day and no one touches it again. A research thread is sustained investment in such a problem:
a goal (an unproved theorem in the knowledge base) plus a log. Each day's due threads are each an item in the frontier-agent inbox (rules in `scripts/daily_claude_threads.md`):
`aftd thread today` gives the threads due today (the longest-untouched first, `thread_per_day` per day), each with its goal,
log, ladder (the proved and unproved statements below the goal, plus the statements newly added for this thread carrying `"thread": "RT-n"`),
and the proof attempts and experiments in memory; work continues from the `next` of the last log, and when done it must run `aftd thread log RT-n --tried
--found --next`. Whether there is progress is decided not by how the log is written but by the knowledge base: after `thread_stall_sessions` (3) consecutive sessions in which
no statement is proved, the thread is automatically paused, giving its place to other problems (`resume` requires a reason); when the goal is proved or
refuted, it is closed automatically. At most `thread_max_active` (3) at a time. Unit tests: `tests/test_threads.py`.

## Daily paper reading: the open problem list

The scout (`aftd/agents/scout.py`) is the Proposer's reading: it records the open problems in new papers into a
list. The list is separate from the DAG: the sentence at the end of a paper saying "we do not know whether ... holds" is not yet a Lean declaration, and formalizing it
faithfully is the job of step 2 above.

```bash
python3 -m aftd scout                      # one day's reading: fetch → screen → close reading → write the list
python3 -m aftd scout --dry-run            # only list new papers not yet read
python3 -m aftd scout --days 7 --max-papers 20
python3 -m aftd scout --arxiv 2610.01024 2609.17418   # skip fetching, read these papers directly

python3 -m aftd problems                   # list (--status open --topic fair_division -v)
python3 -m aftd problems show OP-4
python3 -m aftd problems papers            # which papers the scout read / screened out / skipped
python3 -m aftd problems set-status OP-4 dropped --note "trivial"
python3 -m aftd problems link OP-4 some_node --role partial
python3 -m aftd problems add --title ... --statement @q.txt --source arXiv:... --topic ...
python3 -m aftd problems export            # -> export/open-problems.md (rewritten automatically after every scout)
```

**One reading has four steps.**

1. **Fetch.** arXiv's OAI-PMH (`oaipmh.arxiv.org`, the interface arXiv provides for bulk harvesting): by the groups containing
   `scout_categories` (default cs.GT, econ.TH, cs.DS, cs.CC, cs.DM) (cs, econ, math),
   take the records announced within the window, and only those whose identifier is not earlier than the window's starting month count as new papers (identifiers are assigned at announcement, so papers held up in
   moderation for several weeks still count, and revisions of old papers do not). **Conference papers** also go through arXiv: authors write "Full
   version of the EC 2026 paper" or "to appear in SODA 2027" in the comment, so `scout_venues` is "conference →
   comment phrase", matched together with the year in the comments of the same batch of records (DBLP has an anti-crawler challenge and OpenAlex's
   conference coverage is incomplete, so this is the only method that is reliable every day). When OAI-PMH fails it falls back to the arXiv search API (by submission-date
   window, searching `co:` for conferences), and failing that to the announcement list of rss.arxiv.org (rebuilt only at US Eastern midnight, before which it is the previous
   announcement). The window is "the last `scout_lookback_days` days", and papers already read are recorded in `scouted_papers` and not read again.
   Papers matching `scout_avoid` (a regex) are skipped outright. Full texts do not go through these interfaces; see step 3.
2. **Screen.** Abstracts go to the model in batches of 40, keeping only those with "formalizable mathematical content, **and** which left a question or
   have a result whose proof is not long and whose objects are formalizable", and assigning a topic (which must be in the curriculum).
3. **Close reading.** The full text goes into the corpus `papers/scout/` (the Proposer can later `paper_search` it too).
   First, mechanically extract the passages where "the paper itself says what is unsolved": preferably whole Open problems / Conclusion /
   Discussion / Future work sections, otherwise windows near cue words such as "conjecture", "remains open", "we do not know"; then the model writes them up as list entries.
   It also records the results the paper **has proved** that are worth formalizing (at most 3 per paper, main theorem first): the model reads the first
   few mechanically extracted theorem passages (headings like `### Theorem 1.2 .` and the start of the proof after them), and each needs an excerpt of the original (checked verbatim in the same way), the theorem number, a self-contained
   statement and a proof sketch. They go into the `paper_results` table (`PR-n`), not into the open
   problem list, and not onto the website's open problems page; the daily to-do (`logs/daily-<date>.md`) lists them in a separate section, and
   when formalizing they are attached via `aftd add`'s `paper_result: "PR-n"`, with the proof sketch automatically becoming the prover's `plan`.
4. **Export** `export/open-problems.md`.

**Two kinds of entries, checked differently:**

| origin | What it is | Mechanical check |
|---|---|---|
| `stated` | Posed by the paper itself: numbered conjectures, explicitly stated open problems, the upper/lower bound gaps it points out | The `quote` must be an excerpt of the original, appearing **verbatim in the full text** ignoring case/punctuation/whitespace (≥6 words). A paraphrased quotation is rejected, and the model must either copy the original sentence or change it to `proposed` |
| `proposed` | **Posed by the scout itself** from the paper's content: cases the method looks like it generalizes to, the other half of a one-directional characterization, the next unhandled n | Must have a `rationale` (what the paper proved, what it did not touch, why this is open); at most 2 per paper |

Also: the topic must exist; entries with the same title, or the same source and position, are not collected twice; when a paper **claims to have solved** an entry already
on the list, it must attach an excerpt of the original, and the status becomes `reported_solved`: that is the paper's claim, not our check, and only
keeps the Proposer from spending effort on it.

**Status.** Only `open` / `reported_solved` / `dropped` are stored; the others are **derived** from the knowledge base: having a
linked node means `formalized`, and a linked theorem with role `statement` or `negation` being proved by Lean means
`settled_in_lean`. A `partial` (special case, small case, one direction) being proved counts only as progress. The list has no other kind of
"solved".

**Connection to the Proposer.** When the scheduler assigns the Proposer a topic, it puts the entries under that topic still `open`
(ranked by tractability × interest, at most `open_problems_in_prompt`) into the prompt. A theorem the Proposer
submits can carry `open_problem: "OP-4"` and `open_problem_role`: the node automatically carries
`meta.open_problem` (it is not rejected, only parked, with split budget 6), and the list entry is automatically linked and becomes `formalized`.
Pointing to a nonexistent entry, or one already dropped / reported_solved / settled, is rejected.

**Runs every day.** Called by `aftd daily`, and `aftd scout` can also be run on its own.

It uses the Proposer's model (can be specified separately with `"scout": {...}`). On Gemini Flash, close reading of one paper costs about $0.05–0.08,
and 10 papers a day plus screening is about $1. Unit tests: `tests/test_scout.py` (seconds, no Lean / API key / network needed).

## Configuration

Copy `aftd.config.example.json` to `aftd.config.json` to override the defaults.

`active_domains` defaults to `["tcs"]`: spreading one run over all 49 topics would be too thin,
so enabling other domains is an explicit action (change the config, or `--domain`). Setting it to `[]` means all on.

All three agents default to `claude-opus-5` (the prover uses `effort: xhigh`, since long-chain agentic reasoning
benefits most from effort). To save money the proposer can be lowered to `claude-sonnet-5`; **lowering the prover is not recommended**:
Lean proving is the hardest part here, and a weak model wastes a great many Lean loops.

### Switching provider

`provider` supports `"anthropic"` (default) and `"gemini"`. The agent loop itself is provider-independent,
with the fork only at `llm.make_llm`; `llm/gemini.py` wraps the Google Generative Language REST API
into the same `Reply`, and stores Gemini's raw parts back into the history unchanged: Gemini 3's
`thoughtSignature` must be carried back verbatim, so that multi-turn tool calls do not lose their memory. It uses only standard-library HTTP,
so `anthropic` remains the only third-party dependency.

```json
{
  "provider": "gemini",
  "gemini_key_file": "api_keys/gemini_api.txt",
  "manager":  {"model": "gemini-3.8-flash", "effort": "high",  "max_tokens": 32000},
  "proposer": {"model": "gemini-3.8-flash", "effort": "high",  "max_tokens": 32000},
  "prover":   {"model": "gemini-3.8-flash", "effort": "xhigh", "max_tokens": 48000}
}
```

`effort` maps to Gemini's `thinkingLevel` (only low/medium/high, with `xhigh`/`max` saturating to
high); `gemini-2.x` uses `thinkingBudget`. Cost readings use public list prices, and for preview models they are estimates.

`workers > 1` proves several mutually independent nodes in parallel, each worker occupying one REPL process
(each about 4–6 GB of resident memory, so set it according to the amount of memory).

## Adding a new domain

Append a `Domain` in `aftd/kb/curriculum.py`, then add its name to `DOMAINS`:

```python
NEW = Domain(
    "differential_geometry", "Differential Geometry",
    "What this domain is, in one paragraph.",
    "Where what already exists in Mathlib lives: `Mathlib/Geometry/Manifold/` ...",   # this one is critical
    (Topic("smooth_manifolds", "Smooth Manifolds", "Scope of coverage...", 20),
     ...),
)
```

`mathlib_hint` is not decoration: it decides whether the agent stands on Mathlib's shoulders, or rebuilds a set of
inferior definitions itself and loses contact with the entire Mathlib ecosystem. Topic names must be unique across all domains
(asserted at startup). After the change just run `python3 -m aftd init`: new topics are written in,
and old topics that were renamed/deleted and have no nodes attached are cleaned up automatically.

---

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
For details see [papers/README.md](papers/README.md).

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


---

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

## Current curriculum

| domain | topics | target |
|---|---|---|
| `tcs` | computability, automata and formal languages, complexity classes, hierarchy theorems, NP-completeness, space complexity, circuit lower bounds, randomized computation, interactive proofs and PCP, approximation and inapproximability, algorithms, data structures, graph theory, combinatorics, information theory and coding, cryptography, learning theory, proof complexity, distributed and parallel, streaming and sublinear, communication complexity, online algorithms, quantum, algebraic and lattice complexity | 505 |
| `optimization` | convex analysis, LP duality, convergence rates of first-order methods, submodular and combinatorial optimization, integer and polyhedral optimization | 115 |
| `probability_statistics` | measure-theoretic probability, limit theorems, concentration inequalities, estimation theory, hypothesis testing, minimax lower bounds | 135 |
| `logic_foundations` | set theory, model theory, proof theory, incompleteness and definability | 75 |
| `game_theory_economics` | equilibria, social choice, mechanism design and auctions, fair division (including an open target: the implication Garg–Sharma left undecided), matching markets (including an open target: the Shield-Core upper bound), general equilibrium and cooperative games (including an open target: Fried's swing rigidity conjecture), combinatorial games | 175 |
| `physics` | Lagrangian and Hamiltonian mechanics, quantum mechanics, statistical mechanics and thermodynamics, special relativity and Minkowski geometry, classical field theory and electromagnetism | 110 |
| `number_theory` | elementary number theory (including two open targets: uniqueness of crystal decomposition, the 1 at both ends of weakly continuous sequences) | 30 |

---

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

## License

AFTD is released under the [MIT License](LICENSE). Lean modules imported from other projects keep their own
license and copyright, stated in each module's header; these are mostly [Apache-2.0](LICENSES/Apache-2.0.txt).
