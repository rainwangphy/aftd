#!/bin/zsh
# The daily research cycle, appended to logs/daily.log. Run by launchd once
# `scripts/install_daily_launchd.sh` has installed it.
#
#   1. the agents read the day's papers into the open-problem list (cheap model)
#   2. Claude Code states the problems in Lean and decides who proves each
#      theorem: routine ones to the agents, the rest it keeps
#      (scripts/daily_claude_state.md)
#   3. the agents' Prover works the queue, except what Claude Code kept
#   4. Claude Code proves what it kept and what the agents failed on, where
#      it judges that worth it (scripts/daily_claude_prove.md)
#   5. News, commit, site. Both pushes first merge what was pushed from
#      elsewhere (aftd/gitsync.py; scripts/publish.py for the site)
#
# Without a Claude Code binary the agents run the whole day alone (`aftd daily`).
#
#   AFTD_PYTHON       the Python with aftd's dependencies
#   AFTD_CLAUDE       the Claude Code binary (default: the newest one the
#                     VS Code extension ships, then `claude` on PATH)
#   AFTD_CLAUDE_MODEL model for Claude Code (default: opus)
#   AFTD_HOURS        Claude Code's first pass, in hours (default 3)
#   AFTD_PROVE_HOURS  Claude Code's second pass, in hours (default 3)
cd "${0:A:h}/.." || exit 1
mkdir -p logs
# launchd starts with a bare PATH: Lean (`lake`) lives under elan.
export PATH="$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
export AFTD_DAY="$(date +%Y-%m-%d)"
CLAUDE="${AFTD_CLAUDE:-$(ls -d "$HOME"/.vscode/extensions/anthropic.claude-code-*/resources/native-binary/claude 2>/dev/null | sort -V | tail -1)}"
[[ -x "$CLAUDE" ]] || CLAUDE="$(command -v claude)"
# One Claude Code pass: its instructions, and a deadline it is told about plus
# a hard stop an hour later in case it never returns.
claude_pass() {
  print "driver: $1 (Claude Code: $CLAUDE)"
  export AFTD_DEADLINE=$(( $(date +%s) + $3 * 3600 ))
  "$CLAUDE" -p "$(cat $2)" \
    --model "${AFTD_CLAUDE_MODEL:-opus}" \
    --allowedTools "Bash" "Read" "Edit" "Write" "Glob" "Grep" &
  local pid=$!
  while kill -0 $pid 2>/dev/null; do
    if (( $(date +%s) > AFTD_DEADLINE + 3600 )); then
      print "driver: past the deadline, stopping Claude Code"; kill $pid; break
    fi
    sleep 60
  done
  wait $pid
}
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S')"
  # Work pushed from elsewhere first, so the day runs on the newest code. A
  # merge that would conflict is left undone (and logged); the run goes on.
  "$AFTD_PYTHON" -m aftd.gitsync || print "driver: origin not merged; see above"
  if [[ -n "$CLAUDE" && -x "$CLAUDE" && "$1" != "--agents-only" ]]; then
    print "driver: reading (agents)"
    "$AFTD_PYTHON" -m aftd daily --phase read
    claude_pass "stating in Lean" scripts/daily_claude_state.md "${AFTD_HOURS:-3}"
    print "driver: proving (agents)"
    "$AFTD_PYTHON" -m aftd daily --phase prove
    claude_pass "proving what the agents could not" scripts/daily_claude_prove.md "${AFTD_PROVE_HOURS:-3}"
    # The results go out first; explanations are slow (Lean traces, one model
    # call per theorem) and follow with a second site update.
    print "driver: publishing"
    "$AFTD_PYTHON" -m aftd daily --phase publish --no-explain
    print "driver: explaining"
    "$AFTD_PYTHON" -m aftd daily --phase explain
  else
    print "driver: agents only"
    "$AFTD_PYTHON" -m aftd daily
  fi
# zsh reads a script as it runs: exit on this line, so an edit to this file
# during a run is never read from a stale offset after the block finishes.
} >> logs/daily.log 2>&1; exit
