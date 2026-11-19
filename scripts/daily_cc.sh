#!/bin/zsh
# The daily cycle driven by one Claude Code session: it runs the agents' steps
# (scripts/daily.sh --step), does the Lean stating and proving itself, and
# fixes the code when a step breaks (scripts/daily_claude_run.md). Scheduled
# by `scripts/install_daily_cron.sh`. Its own output goes to
# logs/daily-cc-<day>.log, the steps' to logs/daily.log.
#
# Run it from a checkout used for nothing else: Claude Code edits and commits
# the code there, on master.
#
#   AFTD_PYTHON, AFTD_CLAUDE, AFTD_CLAUDE_MODEL as in scripts/daily.sh
#   AFTD_CC_HOURS     hard stop for the whole day, in hours (default 16)
#   CLAUDE_CONFIG_DIR where Claude Code keeps its login, if not ~/.claude
cd "${0:A:h}/.." || exit 1
mkdir -p logs
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
export AFTD_AGENT=claude  # what its Claude Code records is operator:claude
export AFTD_DAY="$(date +%Y-%m-%d)"
# `claude_code: false` in the config takes Claude Code out of the loop: the
# agents then do all of it (aftd/config.py), and this run does nothing.
if ! "$AFTD_PYTHON" -c "import sys; from aftd.config import Config; sys.exit(0 if Config.load().claude_code else 1)" 2>/dev/null; then
  print "$(date '+%F %T') claude_code is off in the config; no Claude Code run"
  exit 0
fi
# The cores the daemon proves on (the least busy ones when it is not running):
# Claude Code's own Lean runs share them, so AFTD stays within daemon_cores.
CORES="$("$AFTD_PYTHON" -m aftd daemon cores 2>/dev/null)"
N="$(print -r -- "$CORES" | tr ',' '\n' | grep -c .)"
(( N > 0 )) && export LEAN_NUM_THREADS="$N"
PIN=()
[[ -n "$CORES" ]] && command -v taskset >/dev/null && PIN=(taskset -c "$CORES" nice -n 19)
CLAUDE="${AFTD_CLAUDE:-$(command -v claude)}"
LOG="logs/daily-cc-$AFTD_DAY.log"
if [[ ! -x "$CLAUDE" ]]; then
  print "=== $(date '+%Y-%m-%d %H:%M:%S') no Claude Code; the agents run the day" >> "$LOG"
  exec zsh scripts/daily.sh --agents-only
fi
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S') Claude Code drives the day ($CLAUDE)"
  "${PIN[@]}" timeout --kill-after=5m "${AFTD_CC_HOURS:-16}h" \
    "$CLAUDE" -p "$(cat scripts/daily_claude_run.md)" \
    --model "$(zsh scripts/claude_model.sh)" \
    --allowedTools "Bash" "Read" "Edit" "Write" "Glob" "Grep"
  rc=$?; print "=== $(date '+%Y-%m-%d %H:%M:%S') Claude Code exited $rc"
} >> "$LOG" 2>&1; exit
