#!/bin/zsh
# The research blog, as soon as a result is research-level: from cron every
# 30 minutes, this drafts a post for each research-level result without one
# (`aftd blog draft`), has Claude Code review the drafts
# (scripts/daily_claude_blog.md) and publishes what it approved at once. The
# News calls a result research-level only once its post is approved
# (kb/research.py `announced`), so the posts must be ready by the 20:00
# publish, not reviewed the next day. It does nothing while the daily's
# Claude Code or the explain step runs, or another review is under way.
#
#   AFTD_PYTHON, AFTD_CLAUDE, AFTD_CLAUDE_MODEL as in scripts/daily.sh
#   CLAUDE_CONFIG_DIR where Claude Code keeps its login, if not ~/.claude
cd "${0:A:h}/.." || exit 1
mkdir -p logs
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
pgrep -f "daily.sh --step explain" >/dev/null && exit 0
pgrep -f "scripts/daily_cc.sh" >/dev/null && exit 0
exec 9>logs/.blog-review.lock
flock -n 9 || exit 0
LOG="logs/blog-review-$(date +%Y-%m-%d).log"
"$AFTD_PYTHON" -m aftd blog draft >> "$LOG" 2>&1
"$AFTD_PYTHON" -m aftd blog list 2>/dev/null | grep -q '\[draft\]' || exit 0
"$AFTD_PYTHON" -c "import sys; from aftd.config import Config; sys.exit(0 if Config.load().claude_code else 1)" 2>/dev/null || exit 0
CLAUDE="${AFTD_CLAUDE:-$(command -v claude)}"
[[ -x "$CLAUDE" ]] || exit 0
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
