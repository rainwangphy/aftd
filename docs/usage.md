# Installation and use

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

# Daily research loop: read papers → pose questions and turn them into Lean → prove → explain → update the website (see daily-loop.md)
python3 -m aftd daily
python3 -m aftd daily --no-publish           # no commit, no website update
python3 -m aftd daily --phase read           # by phase: read / prove / publish / report
python3 -m aftd add spec.json --daily        # statements/proofs written externally, entered after the Lean check
python3 -m aftd import spec.json --estimate  # Lean proofs written by others: estimate first (no Lean is run)
python3 -m aftd import spec.json             # then compile locally, entered only if it passes (see importing.md)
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

# Explain the proofs in plain language (see daily-loop.md)
python3 -m aftd interpret --name self_halting_problem_undecidable
python3 -m aftd interpret --domain tcs --write --lang 简体中文
# Run Lean only, no model calls: fill in the goals before and after each tactic of every theorem (used by the website's proof stepper)
python3 -m aftd trace --dry-run             # see what needs filling
python3 -m aftd trace --workers 3           # interruptible and resumable; --retry-failed retries failures

# Export
python3 -m aftd export --out export/kb.md
python3 scripts/board.py --out board.html # results board (with acknowledgments), see "Results board" below
python3 scripts/publish.py                # publish to the public repository aftd-platform, see public-site.md
python3 scripts/dag_page.py --out dag.html
python3 -m aftd graph --out kb.dot && dot -Tsvg kb.dot -o kb.svg
python3 -m aftd verify                    # full offline re-verification with lake build (slow)
```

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

## Results board and acknowledgments

`scripts/board.py` renders all **machine-verified** declarations into one self-contained HTML page: grouped by
domain → topic, searchable, filterable by theorem/definition/funder, and each entry can be expanded to show the
Lean source and the result of `#print axioms`. This is the version for "people who do not read Lean line by line"
(`aftd export` is the same content as Markdown, and `scripts/dag_page.py` is the dependency graph).

```bash
python3 scripts/board.py --out board.html
```

Who paid is recorded in `funding.json` (copy `scripts/funding.example.json` to the root; `at` is the date the money arrived):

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
When `funding.json` is missing or empty the whole acknowledgments block does not appear, and the page works as usual.

The unit tests that audit this accounting are in `tests/test_board.py` (seconds, no Lean / API key needed).
