#!/bin/zsh
# The daily research cycle, appended to logs/daily.log. Run by launchd once
# `scripts/install_daily_launchd.sh` has installed it.
#
# Claude Code drives it (scripts/daily_claude.md): it runs the agents'
# machine phase, takes over what they could not do, and publishes. Without a
# Claude Code binary the agents run the whole day alone (`aftd daily`).
#
#   AFTD_PYTHON       the Python with aftd's dependencies
#   AFTD_CLAUDE       the Claude Code binary (default: the newest one the
#                     VS Code extension ships, then `claude` on PATH)
#   AFTD_CLAUDE_MODEL model for Claude Code (default: opus)
#   AFTD_HOURS        stop starting new work after this many hours (default 8)
cd "${0:A:h}/.." || exit 1
mkdir -p logs
export PATH="/opt/homebrew/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
export AFTD_DAY="$(date +%Y-%m-%d)"
export AFTD_DEADLINE=$(( $(date +%s) + ${AFTD_HOURS:-8} * 3600 ))
CLAUDE="${AFTD_CLAUDE:-$(ls -d "$HOME"/.vscode/extensions/anthropic.claude-code-*/resources/native-binary/claude 2>/dev/null | sort -V | tail -1)}"
[[ -x "$CLAUDE" ]] || CLAUDE="$(command -v claude)"
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S')"
  if [[ -n "$CLAUDE" && -x "$CLAUDE" && "$1" != "--machine-only" ]]; then
    # The agents' part runs here, not inside Claude Code: it takes hours, and
    # a tool call there is cut off after ten minutes.
    print "driver: agents (machine phase)"
    "$AFTD_PYTHON" -m aftd daily --phase machine
    print "driver: Claude Code takes over ($CLAUDE)"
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
  else
    print "driver: agents only"
    "$AFTD_PYTHON" -m aftd daily
  fi
} >> logs/daily.log 2>&1
