#!/bin/zsh
# Claude Code works its inbox (aftd/kb/inbox.py): what the agents handed up,
# the blog posts to review, the day's research threads and questions. From
# cron every 10 minutes: it drafts the blog posts due (`aftd blog draft`, each
# an urgent item), then starts a session when one is due (`aftd inbox due`: an
# urgent item at any hour, any item in `cc_hours`), at most one at a time and
# for at most `cc_session_minutes`. The session takes items one by one
# (scripts/claude_inbox.md); what it approved for the blog goes on the site at
# once. Its output goes to logs/inbox-cc-<day>.log.
#
# Run it from a checkout used for nothing else: Claude Code edits and commits
# the code there, on master.
#
#   AFTD_PYTHON, AFTD_CLAUDE, AFTD_CLAUDE_MODEL as in scripts/daily.sh
#   CLAUDE_CONFIG_DIR where Claude Code keeps its login, if not ~/.claude
cd "${0:A:h}/.." || exit 1
mkdir -p logs
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
export AFTD_DAY="$(date +%Y-%m-%d)"
# The publication commits and pushes; a session's merge must not run beside it.
pgrep -f "daily.sh --step (publish|weekly|explain)" >/dev/null && exit 0
[[ -n "$(find logs/.inbox-cc.limited -mmin -60 2>/dev/null)" ]] && exit 0
exec 9>logs/.inbox-cc.lock
flock -n 9 || exit 0
LOG="logs/inbox-cc-$AFTD_DAY.log"
"$AFTD_PYTHON" -m aftd blog draft >> "$LOG" 2>&1
WHY="$("$AFTD_PYTHON" -m aftd inbox due 2>/dev/null)" || exit 0
CLAUDE="${AFTD_CLAUDE:-$(command -v claude)}"
[[ -x "$CLAUDE" ]] || exit 0
MINUTES="$("$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().cc_session_minutes)" 2>/dev/null)"
export AFTD_SESSION_END=$(( $(date +%s) + ${MINUTES:-180} * 60 ))
# The cores the daemon proves on: Claude Code's own Lean runs share them.
CORES="$("$AFTD_PYTHON" -m aftd daemon cores 2>/dev/null)"
N="$(print -r -- "$CORES" | tr ',' '\n' | grep -c .)"
(( N > 0 )) && export LEAN_NUM_THREADS="$N"
PIN=()
[[ -n "$CORES" ]] && command -v taskset >/dev/null && PIN=(taskset -c "$CORES" nice -n 19)
touch logs/.inbox-cc.start
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S') Claude Code session: $WHY"
  "$AFTD_PYTHON" -m aftd.gitsync
  "${PIN[@]}" timeout --kill-after=5m "$(( ${MINUTES:-180} + 15 ))m" \
    "$CLAUDE" -p "$(cat scripts/claude_inbox.md)" \
    --model "${AFTD_CLAUDE_MODEL:-opus}" \
    --allowedTools "Bash" "Read" "Edit" "Write" "Glob" "Grep"
  print "=== $(date '+%Y-%m-%d %H:%M:%S') Claude Code exited $?"
  # A session that hit the usage limit still exits 0: wait an hour before the next.
  if tail -n 40 "$LOG" | grep -q "hit your .*limit"; then
    touch logs/.inbox-cc.limited
    print "=== Claude Code's usage limit: no session for an hour"
  fi
  if [[ -n "$(find platform/web/blog -name '*.json' -newer logs/.inbox-cc.start 2>/dev/null)" ]]; then
    "$AFTD_PYTHON" -m aftd blog publish
    print "=== $(date '+%Y-%m-%d %H:%M:%S') blog publish exited $?"
  fi
} >> "$LOG" 2>&1
