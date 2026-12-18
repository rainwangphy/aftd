#!/bin/zsh
# The proposing lane's session (aftd/daemon.py `propose`): `propose_agent`
# (Codex by default) raises new research questions by scripts/codex_propose.md
# and pitches them through `aftd candidates pitch`. One at a time (the lock
# logs/.propose.lock), for at most `propose_session_minutes`. Its output goes
# to logs/propose-<day>.log.
#
#   AFTD_PYTHON, AFTD_CLAUDE, AFTD_CODEX as in scripts/inbox_cc.sh
#
# Codex runs as in scripts/inbox_cc.sh: its workspace-write sandbox with the
# network on (the Referee, the web), `--approve-for-me`, the denylist in
# .codex/rules/frontier.rules, and live web search.
cd "${0:A:h}/.." || exit 1
mkdir -p logs
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
export AFTD_DAY="${AFTD_DAY:-$(date +%Y-%m-%d)}"
exec {LOCKFD}>logs/.propose.lock
flock -n $LOCKFD || exit 0
conf() { "$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().$1)" 2>/dev/null }
AGENT="$(conf propose_agent)"; AGENT="${AGENT:-codex}"
MINUTES="$(conf propose_session_minutes)"
export AFTD_AGENT=$AGENT
export AFTD_SESSION_END=$(( $(date +%s) + ${MINUTES:-90} * 60 ))
CORES="$("$AFTD_PYTHON" -m aftd daemon cores 2>/dev/null)"
PIN=()
[[ -n "$CORES" ]] && command -v taskset >/dev/null && PIN=(taskset -c "$CORES" nice -n 19)
# What became of the questions raised so far, for the session to read first.
"$AFTD_PYTHON" -m aftd candidates outcomes --write >/dev/null 2>&1
PROMPT="$(cat scripts/codex_propose.md)"
if [[ $AGENT == codex ]]; then
  CODEX="${AFTD_CODEX:-$(command -v codex)}"
  [[ -x "$CODEX" ]] || { print "propose: no codex"; exit 1 }
  export CODEX_HOME="$(zsh scripts/codex_account.sh)"
  MODEL="$(conf codex_model)"; EFFORT="$(conf codex_effort)"
  RUN=("$CODEX" --search exec --approve-for-me -c sandbox_workspace_write.network_access=true
       -c allow_login_shell=false
       ${EFFORT:+-c} ${EFFORT:+model_reasoning_effort=\"$EFFORT\"} ${MODEL:+-m} ${MODEL:+$MODEL}
       "$PROMPT

\`kill\` is refused in these sessions: poll a job you run in the background with
\`ps -p \$PID\` or its log, not \`kill -0\`.")
else
  CLAUDE="${AFTD_CLAUDE:-$(command -v claude)}"
  RUN=("$CLAUDE" -p "${PROMPT/#You are Codex/You are Claude Code}" --model "$(zsh scripts/claude_model.sh)"
       --allowedTools "Bash" "Read" "Glob" "Grep" "WebSearch" "WebFetch" "Write")
fi
LOG="logs/propose-$AFTD_DAY.log"
START=$(date +%s)
OUT="logs/.propose.out"
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S') proposing session ($AGENT, ${MINUTES:-90} min)"
  "${PIN[@]}" timeout --kill-after=5m "$(( ${MINUTES:-90} + 10 ))m" "${RUN[@]}" </dev/null 2>&1 \
    | tee "$OUT"
  RC=${pipestatus[1]}
  print "=== $(date '+%Y-%m-%d %H:%M:%S') proposing session exited $RC"
  # At its usage limit: the agent's other sessions wait an hour too (inbox_cc.sh).
  if tail -n 40 "$OUT" | grep -qi "hit your .*limit"; then
    if [[ $AGENT == codex ]]; then
      print "=== $(zsh scripts/codex_account.sh hit "$CODEX_HOME")"
    else
      touch "logs/.inbox-cc.limited.$AGENT"
      print "=== $AGENT's usage limit: none of its sessions for an hour"
    fi
  fi
  # Failed within minutes (out of credits, at capacity): not one of the day's
  # sessions (aftd/daemon.py `propose_unstart`); the lane waits an hour, as at a limit.
  if (( RC != 0 && $(date +%s) - START < 600 )); then
    "$AFTD_PYTHON" -c "from aftd.daemon import propose_unstart; propose_unstart($START)" \
      && if [[ $AGENT == codex ]]; then zsh scripts/codex_account.sh hit "$CODEX_HOME" >/dev/null
         else touch "logs/.inbox-cc.limited.$AGENT"; fi
    print "=== failed at once: does not count as one of the day's sessions; retry in an hour"
  fi
} >> "$LOG" 2>&1
