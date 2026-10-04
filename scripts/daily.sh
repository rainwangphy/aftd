#!/bin/zsh
# The daily research cycle, appended to logs/daily.log. Run by launchd once
# `scripts/install_daily_launchd.sh` has installed it.
#
#   1. the agents read the day's papers into the open-problem list (cheap model)
#   2. Claude Code states the problems in Lean, and proves what it can
#      (scripts/daily_claude.md)
#   3. the agents' Prover works the whole queue; the Interpreter explains
#   4. News, commit, site
#
# Without a Claude Code binary the agents run the whole day alone (`aftd daily`).
#
#   AFTD_PYTHON       the Python with aftd's dependencies
#   AFTD_CLAUDE       the Claude Code binary (default: the newest one the
#                     VS Code extension ships, then `claude` on PATH)
#   AFTD_CLAUDE_MODEL model for Claude Code (default: opus)
#   AFTD_HOURS        Claude Code's share of the day, in hours (default 4)
cd "${0:A:h}/.." || exit 1
mkdir -p logs
export PATH="/opt/homebrew/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
export AFTD_DAY="$(date +%Y-%m-%d)"
CLAUDE="${AFTD_CLAUDE:-$(ls -d "$HOME"/.vscode/extensions/anthropic.claude-code-*/resources/native-binary/claude 2>/dev/null | sort -V | tail -1)}"
[[ -x "$CLAUDE" ]] || CLAUDE="$(command -v claude)"
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S')"
  if [[ -n "$CLAUDE" && -x "$CLAUDE" && "$1" != "--agents-only" ]]; then
    print "driver: reading (agents)"
    "$AFTD_PYTHON" -m aftd daily --phase read
    print "driver: stating in Lean (Claude Code: $CLAUDE)"
    export AFTD_DEADLINE=$(( $(date +%s) + ${AFTD_HOURS:-4} * 3600 ))
    "$CLAUDE" -p "$(cat scripts/daily_claude.md)" \
      --model "${AFTD_CLAUDE_MODEL:-opus}" \
      --allowedTools "Bash" "Read" "Edit" "Write" "Glob" "Grep" &
    pid=$!
    # A hard stop one hour past the deadline, in case it never returns.
    while kill -0 $pid 2>/dev/null; do
      if (( $(date +%s) > AFTD_DEADLINE + 3600 )); then
        print "driver: past the deadline, stopping Claude Code"; kill $pid; break
      fi
      sleep 60
    done
    wait $pid
    print "driver: proving (agents)"
    "$AFTD_PYTHON" -m aftd daily --phase prove
    print "driver: publishing"
    "$AFTD_PYTHON" -m aftd daily --phase publish
  else
    print "driver: agents only"
    "$AFTD_PYTHON" -m aftd daily
  fi
} >> logs/daily.log 2>&1
