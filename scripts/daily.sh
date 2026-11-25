#!/bin/zsh
# The daily research cycle, appended to logs/daily.log. Run by launchd once
# `scripts/install_daily_launchd.sh` has installed it. On the server the day is
# driven by one Claude Code session instead (scripts/daily_cc.sh, scheduled by
# `scripts/install_daily_cron.sh`): it runs the agents' steps with --step, does
# steps 2 and 4 itself, and fixes what breaks.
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
#   6. on a Sunday, the week's report (on a month's last day, the month's),
#      committed and published after the day's own
#
# Without a Claude Code binary the agents run the whole day alone (`aftd daily`).
#
#   zsh scripts/daily.sh                 the whole day
#   zsh scripts/daily.sh --agents-only   the whole day without Claude Code
#   zsh scripts/daily.sh --step NAME     one of the agents' steps: sync, read,
#                                        prove, publish, explain, weekly; the log ends
#                                        with its exit status
#
#   AFTD_PYTHON       the Python with aftd's dependencies
#   AFTD_CLAUDE       the Claude Code binary (default: the newest one the
#                     VS Code extension ships, then `claude` on PATH)
#   AFTD_CLAUDE_MODEL model for Claude Code (default: fable)
#   AFTD_HOURS        Claude Code's first pass, in hours (default 3)
#   AFTD_PROVE_HOURS  Claude Code's second pass, in hours (default 3)
#   AFTD_DAY          the day (default today); fixed by whoever runs the steps
cd "${0:A:h}/.." || exit 1
mkdir -p logs
# launchd and cron start with a bare PATH: Lean (`lake`) lives under elan.
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
export AFTD_AGENT=claude  # what its Claude Code records is operator:claude
export AFTD_DAY="${AFTD_DAY:-$(date +%Y-%m-%d)}"
CLAUDE="${AFTD_CLAUDE:-$(ls -d "$HOME"/.vscode/extensions/anthropic.claude-code-*/resources/native-binary/claude(N) 2>/dev/null | sort -V | tail -1)}"
[[ -x "$CLAUDE" ]] || CLAUDE="$(command -v claude)"
# One Claude Code pass: its instructions, and a deadline it is told about plus
# a hard stop an hour later in case it never returns.
claude_pass() {
  print "driver: $1 (Claude Code: $CLAUDE)"
  export AFTD_DEADLINE=$(( $(date +%s) + $3 * 3600 ))
  "$CLAUDE" -p "$(cat $2)" \
    --model "$(zsh scripts/claude_model.sh)" \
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
step() {
  case $1 in
    # Work pushed from elsewhere first, so the day runs on the newest code. A
    # merge that would conflict is left undone (and logged); the run goes on.
    sync) "$AFTD_PYTHON" -m aftd.gitsync || print "driver: origin not merged; see above" ;;
    # The early read (scripts/daily_read.sh, an hour before the day) may still
    # be running: wait for it, then read what it could not see yet -- arXiv
    # can announce late. A second read takes only the papers not read before.
    read) print "driver: reading (agents)"
      flock -w 7200 logs/.read.lock "$AFTD_PYTHON" -m aftd daily --phase read ;;
    prove) print "driver: proving (agents)"
      "$AFTD_PYTHON" -m aftd daily --phase prove ;;
    # The results go out first; explanations are slow (Lean traces, one model
    # call per theorem) and follow with a second site update.
    publish) print "driver: publishing"
      "$AFTD_PYTHON" -m aftd daily --phase publish --no-explain ;;
    # Killed (with its REPLs: the whole process group) two hours past
    # `explain_hours`: a hung explain holds every inbox session off.
    explain) print "driver: explaining"
      H="$("$AFTD_PYTHON" -c "from aftd.config import Config; print(int(Config.load().explain_hours * 60) + 120)" 2>/dev/null)"
      timeout -k 300 "${H:-600}m" "$AFTD_PYTHON" -m aftd daily --phase explain ;;
    # On a Sunday (the last day of a month) the report on the week (month),
    # once the day's own results and explanations are in; other days nothing.
    weekly) print "driver: summary reports"
      "$AFTD_PYTHON" -m aftd daily --phase weekly ;;
    *) print "driver: no step '$1'"; return 2 ;;
  esac
}
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S')${2:+ step $2}"
  if [[ "$1" == "--step" ]]; then
    step "$2"
    # With the time it ended: the status page shows when each reading finished.
    rc=$?; print "driver: step $2 exited $rc at $(date '+%Y-%m-%d %H:%M:%S')"
  elif [[ -n "$CLAUDE" && -x "$CLAUDE" && "$1" != "--agents-only" ]]; then
    step sync
    step read
    claude_pass "stating in Lean" scripts/daily_claude_state.md "${AFTD_HOURS:-3}"
    step prove
    claude_pass "proving what the agents could not" scripts/daily_claude_prove.md "${AFTD_PROVE_HOURS:-3}"
    step publish
    step explain
    step weekly
  else
    step sync
    print "driver: agents only"
    "$AFTD_PYTHON" -m aftd daily
  fi
# zsh reads a script as it runs: exit on this line, so an edit to this file
# during a run is never read from a stale offset after the block finishes.
} >> logs/daily.log 2>&1; exit
