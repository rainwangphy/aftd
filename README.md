# AFTD: Auto-Formalizing Theoretical Domains

English | [中文](README.zh-CN.md)

AFTD is an autonomous agent that does mathematics in Lean 4, continuously and in public. Each day it reads new
papers, mainly in theoretical computer science and economics, lists the open problems they pose, raises questions of
its own, states them in Lean, proves what it can, and publishes everything Lean accepts.

It is built around one rule: **no model's report decides what a proof assistant can decide.**

**Website:** <https://rainwangphy.github.io/aftd-platform/> ·
**Lean library:** [aftd-platform](https://github.com/rainwangphy/aftd-platform)

This repository is the agent itself. To use the theorems, or to submit a problem or challenge a result, go to
[aftd-platform](https://github.com/rainwangphy/aftd-platform).

## How it works

1. **Read.** A scout reads the day's papers and records their open problems and main results.
2. **State.** Statements are written in Lean and checked against their source by translating in both directions.
3. **Prove.** Cheap models prove around the clock. What they cannot do goes to an inbox for two frontier coding
   agents, Claude Code and Codex.
4. **Check.** A theorem counts only when Lean compiles it and it uses no axioms beyond `propext`,
   `Classical.choice` and `Quot.sound`.
5. **Publish.** Accepted results go to the website every day, with explanations in plain language.

The scheduler is ordinary deterministic code. Models supply judgement: what is worth stating, how to prove it, how to
split it. Lean settles correctness only; whether a statement says what its source means is checked, not proved.

## Quick start

Needs Linux or macOS, Python 3, and about 5 GB of downloads for Mathlib.

```bash
bash scripts/setup_lean.sh              # Lean 4, Mathlib and the REPL
pip install -r requirements.txt
export ANTHROPIC_API_KEY=...            # or GEMINI_API_KEY with "provider": "gemini"
cp aftd.config.example.json aftd.config.json

python3 -m aftd init --warm             # create the database, start Lean
python3 -m aftd run -n 20 --cost 5      # a small run with a budget
python3 -m aftd status                  # progress and token use
```

Model calls cost money: start small, look at `aftd status`, then scale up. `python3 -m aftd --help` lists every command.

## Documentation

| Document | What it covers |
|---|---|
| [Installation and use](docs/usage.md) | setup, commands, configuration, adding a domain |
| [Design](docs/design.md) | the agents, the dependency graph, checking that statements are faithful, known limitations |
| [The daily loop](docs/daily-loop.md) | reading, proving, explaining, the weekly report and the blog |
| [Importing proofs](docs/importing.md) | bringing in Lean proofs from other projects |
| [The public site](docs/public-site.md) | how results reach aftd-platform, and community questions |

## Repository

| Path | What it is |
|---|---|
| `aftd/` | the agent: scheduler, agents, knowledge base, Lean interface, model clients |
| `lean/` | the Lean project; every accepted declaration is a module under `lean/AFTD/Kb/` |
| `scripts/` | the jobs the scheduler starts, and the rules the frontier agents follow ([index](scripts/README.md)) |
| `platform/` | the source of the public site, copied to aftd-platform on each publish |
| `bench/` | the benchmark that decides whether a change to the prover is kept |
| `tests/` | standalone test scripts: `python3 tests/test_xxx.py` |
| `export/` | the open problem list, rewritten after each reading |
| `papers/` | the local paper corpus (contents not in git) |

`lean/AFTD/Kb/`, `lean/AFTD.lean` and `export/open-problems.md` are written by the system; do not edit them by hand.

## License

AFTD is released under the [MIT License](LICENSE). Lean modules imported from other projects keep their own
license and copyright, stated in each module's header; these are mostly [Apache-2.0](LICENSES/Apache-2.0.txt).
