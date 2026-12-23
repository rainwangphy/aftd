# Scripts

Jobs the scheduler starts, rules the frontier agents follow, and tools run by hand.

## Started by the scheduler or cron

| File | What it does |
|---|---|
| `daily.sh`, `daily_read.sh`, `daily_cc.sh` | the daily cycle, whole or one step at a time |
| `inbox_cc.sh` | a frontier agent works through its inbox |
| `propose.sh` | a session that raises research questions (`propose_claude.sh` when Claude Code asks them) |
| `campaign_pick.sh` | chooses the problems for the long proof campaigns |
| `screen.sh` | quick pass over the open problems |
| `followup.sh` | next questions from a proved result |
| `improve.sh` | tries a change to the prover on the benchmark |
| `reuse_sweep.sh` | tries new theorems on similar open statements |
| `jobs.sh` | long computations |
| `bundles.sh` | compiled bundles that speed up the Lean REPL |
| `checks.sh` | consistency checks |
| `status_push.sh` | the site's status page |
| `backup.sh` | backup of the database and state (paths are for our server) |
| `claude_model.sh` | the model a Claude Code session runs on |

## Rules for the frontier agents

`claude_inbox.md` covers the inbox as a whole. `daily_claude_*.md` cover its kinds of work: stating, proving, posing
questions, research threads and the blog. `codex_*.md` cover deep sessions, proposing, campaign choice, follow-ups and
improving the prover. `claude_propose*.md` cover posing a question and checking it when Claude Code proposes.

## Run by hand

| File | What it does |
|---|---|
| `setup_lean.sh` | installs Lean, Mathlib and the REPL |
| `install_daily_cron.sh`, `install_daily_launchd.sh` | schedule the daily cycle on Linux or macOS |
| `publish.py`, `snapshot.py` | publish to aftd-platform; the snapshot the site is built from |
| `board.py`, `dag_page.py` | results board and dependency graph as HTML pages |
| `lib_spec.py`, `lean_dep_graph.py` | prepare an import from another Lean library |
| `paper_numbers.py`, `paper_figures.py` | the paper's numbers and figures |
| `eval_recall.py`, `recall_eval.json` | evaluation of memory recall |
