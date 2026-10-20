#!/bin/zsh
# The research blog's review right after the drafts: the explain step drafts
# them in the evening (aftd/daily.py write_blog), and this run, from cron every
# 30 minutes in the evening, has Claude Code review them
# (scripts/daily_claude_blog.md) and publishes what it approved at once,
# instead of waiting for the next day's Claude Code. Nothing to review, the
# explain step still running or another review under way: it does nothing.
#
#   AFTD_PYTHON, AFTD_CLAUDE, AFTD_CLAUDE_MODEL as in scripts/daily.sh
#   CLAUDE_CONFIG_DIR where Claude Code keeps its login, if not ~/.claude
cd "${0:A:h}/.." || exit 1
mkdir -p logs
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
pgrep -f "daily.sh --step explain" >/dev/null && exit 0
exec 9>logs/.blog-review.lock
flock -n 9 || exit 0
"$AFTD_PYTHON" -m aftd blog list 2>/dev/null | grep -q '\[draft\]' || exit 0
"$AFTD_PYTHON" -c "import sys; from aftd.config import Config; sys.exit(0 if Config.load().claude_code else 1)" 2>/dev/null || exit 0
CLAUDE="${AFTD_CLAUDE:-$(command -v claude)}"
[[ -x "$CLAUDE" ]] || exit 0
LOG="logs/blog-review-$(date +%Y-%m-%d).log"
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S') Claude Code reviews the blog drafts"
  timeout --kill-after=5m 50m nice -n 19 \
    "$CLAUDE" -p "$(cat scripts/daily_claude_blog.md)" \
    --model "${AFTD_CLAUDE_MODEL:-opus}" \
    --allowedTools "Bash" "Read" "Edit" "Write" "Glob" "Grep"
  print "=== $(date '+%Y-%m-%d %H:%M:%S') Claude Code exited $?"
  "$AFTD_PYTHON" -m aftd blog publish
  print "=== $(date '+%Y-%m-%d %H:%M:%S') blog publish exited $?"
} >> "$LOG" 2>&1
