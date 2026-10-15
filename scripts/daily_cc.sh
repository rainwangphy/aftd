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
export AFTD_DAY="$(date +%Y-%m-%d)"
# Claude Code poses the day's research questions itself (daily_claude_pose.md),
# so the agents' Proposer does not (aftd/daily.py, pose_from_kb).
export AFTD_QUESTIONS_BY=claude
CLAUDE="${AFTD_CLAUDE:-$(command -v claude)}"
LOG="logs/daily-cc-$AFTD_DAY.log"
if [[ ! -x "$CLAUDE" ]]; then
  print "=== $(date '+%Y-%m-%d %H:%M:%S') no Claude Code; the agents run the day" >> "$LOG"
  exec zsh scripts/daily.sh --agents-only
fi
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S') Claude Code drives the day ($CLAUDE)"
  timeout --kill-after=5m "${AFTD_CC_HOURS:-16}h" \
    "$CLAUDE" -p "$(cat scripts/daily_claude_run.md)" \
    --model "${AFTD_CLAUDE_MODEL:-opus}" \
    --allowedTools "Bash" "Read" "Edit" "Write" "Glob" "Grep"
  print "=== $(date '+%Y-%m-%d %H:%M:%S') Claude Code exited $?"
} >> "$LOG" 2>&1; exit
