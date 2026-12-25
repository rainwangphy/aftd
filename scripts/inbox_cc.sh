#!/bin/zsh
# Claude Code (or Codex, by `cc_agents`) works its inbox (aftd/kb/inbox.py): what the agents handed up,
# the blog posts to review, the day's research threads and questions. From
# the scheduler every half hour, on the hour and at half past: it drafts the blog posts due (`aftd blog draft`, each
# an urgent item), then starts a session when one is due (`aftd inbox due`: an
# urgent item at any hour, any item in `cc_hours`), up to `cc_parallel` at once and
# for at most `cc_session_minutes`. A session takes items one by one
# (scripts/claude_inbox.md); what it approved for the blog goes on the site
# with the day, at the 20:00 publish. Their output goes to logs/inbox-cc-<day>.log.
#
# Run it from a checkout used for nothing else: Claude Code edits and commits
# the code there, on master.
#
#   AFTD_PYTHON, AFTD_CLAUDE, AFTD_CLAUDE_MODEL as in scripts/daily.sh
#   CLAUDE_CONFIG_DIR where Claude Code keeps its login, if not ~/.claude
#   AFTD_CODEX        the Codex CLI, if not `codex` on PATH; its model and
#                     effort are `codex_model`, `codex_effort` in the config,
#                     its speed `codex_service_tier`
#                     (`codex_stuck_model` for a session on a stuck proof)
#
# Codex runs in its workspace-write sandbox, network on, with `--approve-for-me`: what
# needs more is put to Codex's automatic reviewer, and the commands in
# .codex/rules/frontier.rules (force pushes, kill, rm -rf ...) are refused.
cd "${0:A:h}/.." || exit 1
mkdir -p logs
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
export AFTD_DAY="$(date +%Y-%m-%d)"
# The release commits and pushes; a session's merge must not run beside it.
# Anchored: a process that only mentions the step (a shell waiting on it,
# say) held every session off on 22 October.
# The explain step holds nobody off (it did until 17 December, some six hours
# a night with Codex idle), only the site publish at its end (publish.py).
# One held for hours is a hung step, not a release: say so in the day's log.
if HOLD=("${(@f)$(pgrep -f "^(zsh scripts/daily\.sh --step (publish|weekly)|[^ ]*python[0-9.]* [^ ]*scripts/publish\.py)")}") && (( ${#HOLD} )) && [[ -n "${HOLD[1]}" ]]; then
  for p in $HOLD; do
    s=$(ps -o etimes= -p $p 2>/dev/null); s=${s// /}
    (( ${s:-0} > 4 * 3600 )) && print "$(date '+%F %T') inbox: held off by a step running $(( s / 3600 ))h (pid $p: $(ps -o args= -p $p))" >> "logs/inbox-cc-$AFTD_DAY.log"
  done
  exit 0
fi
# Up to `cc_parallel` sessions at once, each holding a slot's lock; `aftd
# inbox next` hands each item to one of them only. Slot k runs the agent
# `cc_agents[(k-1) % len]`; one at its usage limit, or not installed, sits out.
PARALLEL="$("$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().cc_parallel)" 2>/dev/null)"
AGENTS=(${=$("$AFTD_PYTHON" -c "from aftd.config import Config; print(' '.join(Config.load().cc_agents))" 2>/dev/null)})
(( ${#AGENTS} )) || AGENTS=(claude)
CLAUDE="${AFTD_CLAUDE:-$(command -v claude)}"
CODEX="${AFTD_CODEX:-$(command -v codex)}"
ready() {  # the agent is installed and not at its usage limit this hour
  [[ -n "$(find logs/.inbox-cc.limited.$1 -mmin -60 2>/dev/null)" ]] && return 1
  case $1 in
    claude) [[ -x "$CLAUDE" ]] ;;
    codex) [[ -x "$CODEX" ]] ;;
    *) return 1 ;;
  esac
}
LOG="logs/inbox-cc-$AFTD_DAY.log"
# Drafting takes a while: one at a time, whatever the sessions do -- and
# before the slots are counted, so that busy sessions do not stop it (with
# every slot taken, three results waited a day for their drafts, 27 October).
( flock -n 8 && "$AFTD_PYTHON" -m aftd blog draft ) 8>logs/.blog-draft.lock >> "$LOG" 2>&1
BUSY=0; FREE=(); FDS=(); typeset -A BUSY_OF
for k in $(seq 1 ${PARALLEL:-1}); do
  exec {fd}>"logs/.inbox-cc.$k.lock"
  if flock -n $fd; then
    if ready ${AGENTS[$(( (k - 1) % ${#AGENTS} + 1 ))]}; then FREE+=($k); FDS+=($fd); else exec {fd}>&-; fi
  else
    BUSY=$((BUSY + 1)); exec {fd}>&-
    a=${AGENTS[$(( (k - 1) % ${#AGENTS} + 1 ))]}; BUSY_OF[$a]=$(( ${BUSY_OF[$a]:-0} + 1 ))
  fi
done
(( ${#FREE} )) || exit 0
# The deep queue: the parked main statements of open problems, kept topped up
# (`deep_fill` does nothing when no agent here works it).
"$AFTD_PYTHON" -m aftd inbox deepen >> "$LOG" 2>&1
# The first free slot whose agent is due: each agent has its hours
# (`cc_hours`, `codex_hours`), so out of Claude Code's a Codex slot may start.
SLOT=""
for i in $(seq 1 ${#FREE}); do
  k=${FREE[$i]}; a=${AGENTS[$(( (k - 1) % ${#AGENTS} + 1 ))]}
  # Its own sessions only: a Claude Code session at work does not take
  # Codex's deep items (2 November: IN-477 waited from 11:30 behind one).
  if [[ -z "$SLOT" ]] && WHY="$("$AFTD_PYTHON" -m aftd inbox due --busy ${BUSY_OF[$a]:-0} --agent $a 2>/dev/null)"; then
    SLOT=$k; SLOTFD=${FDS[$i]}; AGENT=$a
  else
    fdc=${FDS[$i]}; exec {fdc}>&-
  fi
done
[[ -n "$SLOT" ]] || exit 0
export AFTD_AGENT=$AGENT
# Codex's sessions are longer (`codex_session_minutes`): a deep item takes hours.
KEY=cc_session_minutes; [[ $AGENT == codex ]] && KEY=codex_session_minutes
MINUTES="$("$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().$KEY)" 2>/dev/null)"
export AFTD_DEEP_MINUTES="$("$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().codex_deep_minutes)" 2>/dev/null)"
export AFTD_SESSION_END=$(( $(date +%s) + ${MINUTES:-180} * 60 ))
# The cores the daemon proves on: Claude Code's own Lean runs share them.
CORES="$("$AFTD_PYTHON" -m aftd daemon cores 2>/dev/null)"
N="$(print -r -- "$CORES" | tr ',' '\n' | grep -c .)"
(( N > 0 )) && export LEAN_NUM_THREADS="$N"
PIN=()
[[ -n "$CORES" ]] && command -v taskset >/dev/null && PIN=(taskset -c "$CORES" nice -n 19)
# The session and all it starts in one cgroup with a memory cap: past it the
# kernel kills the largest process (a Lean run), not the session. Without the
# user's systemd (or with the cap 0) the session runs uncapped.
MEM_GB="$("$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().cc_session_memory_gb)" 2>/dev/null)"
export XDG_RUNTIME_DIR="${XDG_RUNTIME_DIR:-/run/user/$(id -u)}"
if (( ${MEM_GB:-0} > 0 )) && systemd-run --user --scope -q true 2>/dev/null; then
  PIN=(systemd-run --user --scope -q -p MemoryMax="${MEM_GB}G" -p MemorySwapMax=0 -- "${PIN[@]}")
fi
PROMPT="$(cat scripts/claude_inbox.md)"
if [[ $AGENT == codex ]]; then
  export AFTD_FRONTIER="Codex"
  # The first Codex account not at its usage limit (scripts/codex_account.sh).
  export CODEX_HOME="$(zsh scripts/codex_account.sh)"
  ACCT="${${CODEX_HOME:t}#.}"
  # `codex_stuck_model` when its first item is a proof the agents are stuck on.
  MODEL="$("$AFTD_PYTHON" -c "from aftd.config import Config; from aftd.kb.store import Store
from aftd.kb.inbox import codex_model; c = Config.load(); print(codex_model(Store(c.db_path), c))" 2>/dev/null)"
  [[ -n "$MODEL" ]] || MODEL="$("$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().codex_model)" 2>/dev/null)"
  EFFORT="$("$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().codex_effort)" 2>/dev/null)"
  TIER="$("$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().codex_service_tier)" 2>/dev/null)"
  export AFTD_MODEL="$MODEL"  # recorded with each item it closes (`aftd inbox stats`)
  # Lean's build output (ir, lib) can live in an external cache through
  # symlinks, side by side there: the session may write that whole folder.
  LEAN_IR_DIR="${PWD}/lean/.lake/build/ir"
  LEAN_WRITE=()
  [[ -d "$LEAN_IR_DIR" ]] && LEAN_WRITE=(--add-dir "${LEAN_IR_DIR:A:h}")
  # Its sandbox with the network on: the session merges and pushes (aftd.gitsync).
  # `--search`: live web search, for the literature (the user, 2026-10-26).
  # No login shell: that rebuilds PATH from /etc/profile and loses elan's lake.
  RUN=("$CODEX" --search exec --approve-for-me "${LEAN_WRITE[@]}" -c sandbox_workspace_write.network_access=true
       -c allow_login_shell=false
       ${EFFORT:+-c} ${EFFORT:+model_reasoning_effort=\"$EFFORT\"}
       ${TIER:+-c} ${TIER:+service_tier=\"$TIER\"} ${MODEL:+-m} ${MODEL:+$MODEL}
       "${PROMPT/#You are Claude Code/You are Codex}

\`kill\` is refused in these sessions: poll a job you run in the background with
\`ps -p \$PID\` or its log, not \`kill -0\`.")
else
  export AFTD_FRONTIER="Claude Code"
  # `claude_model`, `claude_effort` when set, else the usual choice.
  MODEL="$("$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().claude_model)" 2>/dev/null)"
  FIXED="$MODEL"
  [[ -n "$MODEL" ]] || MODEL="$(zsh scripts/claude_model.sh inbox)"
  EFFORT="$("$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().claude_effort)" 2>/dev/null)"
  export AFTD_MODEL="$MODEL"
  RUN=("$CLAUDE" -p "$PROMPT

The session ends when you end your turn, and what runs in the background is
stopped: wait for a job you need (\`sleep\`, under 10 minutes a call)." --model "$MODEL" ${EFFORT:+--effort} ${EFFORT:+$EFFORT}
       --allowedTools "Bash" "Read" "Edit" "Write" "Glob" "Grep" "WebSearch" "WebFetch")
fi
OUT="logs/.inbox-cc.$SLOT.out"
START=$(date +%s)
# Carried by what the session starts, not exported: the other slot's session
# (started below) must not carry it.
TAG="inbox-cc-$SLOT-$START-$$"
touch "logs/.inbox-cc.$SLOT.start"
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S') $AFTD_FRONTIER session $SLOT${MODEL:+ ($MODEL${ACCT:+, $ACCT})}: $WHY"
  # Merge what was pushed elsewhere, only when no other session is at work here.
  (( BUSY == 0 )) && "$AFTD_PYTHON" -m aftd.gitsync
  # A slot still free: whether the backlog wants another session is checked
  # now, not at the next half hour (on 23 October 34 items waited an hour for
  # the second). Without this session's lock, or its slot would look busy.
  if (( BUSY + 1 < ${PARALLEL:-1} )); then
    ( exec {SLOTFD}>&-; exec "${0:A}" ) </dev/null >/dev/null 2>&1 &!
  fi
  "${PIN[@]}" timeout --kill-after=5m "$(( ${MINUTES:-180} + 15 ))m" env AFTD_SESSION_TAG="$TAG" "${RUN[@]}" </dev/null 2>&1 \
    | tee "$OUT"
  rc=${pipestatus[1]}; print "=== $(date '+%Y-%m-%d %H:%M:%S') $AFTD_FRONTIER session $SLOT exited $rc"
  # What the session left running ends with it: a search put in the background
  # by hand, not queued with `aftd compute --long`, has no hours cap and nobody
  # reads it (IN-407 on 31 October left three running for four days).
  left=()
  for e in /proc/<->/environ(N); do
    grep -qzx "AFTD_SESSION_TAG=$TAG" "$e" 2>/dev/null && left+=(${${e:h}:t})
  done
  if (( $#left )); then
    print "=== left running by the session, stopped:"
    ps -o pid=,etime=,args= -p "${(j:,:)left}" | cut -c1-160
    kill $left 2>/dev/null
  fi
  # What it took and did not close goes back now, not when the lease runs out.
  "$AFTD_PYTHON" -c "import sys; from aftd.config import Config; from aftd.kb.store import Store
from aftd.kb.inbox import Inbox
left = Inbox(Store(Config.load().db_path)).release_left(sys.argv[1], float(sys.argv[2]), sys.argv[3])
left and print('=== put back, left taken:', ' '.join(left))" "$AFTD_FRONTIER" "$START" "$TAG"
  # A session that hit the usage limit still exits 0: that agent waits an hour.
  # Its own output only: the other slot's session writes to the log too.
  # A Codex workspace says instead "ERROR: Your workspace is out of credits" and
  # exits 1: unseen, it started 200 sessions in 75 minutes and never went on to
  # the next account (2026-12-24).
  if tail -n 40 "$OUT" | grep -qi "hit your .*limit" \
     || { [[ $AGENT == codex ]] && (( rc )) && tail -n 5 "$OUT" | grep -q "^ERROR: .*out of credits" }; then
    hit="$([[ $AGENT == claude ]] && zsh scripts/claude_model.sh note "$OUT")"
    if [[ -n "$hit" && -z "$FIXED" ]]; then
      # One model's limit: the next session runs on another (scripts/claude_model.sh).
      print "=== $AFTD_FRONTIER's $hit limit: its sessions run on $(zsh scripts/claude_model.sh) until it resets"
    elif [[ $AGENT == codex ]]; then
      # One account's limit: the next session runs on another, if one is left.
      print "=== $(zsh scripts/codex_account.sh hit "$CODEX_HOME")"
    else
      touch "logs/.inbox-cc.limited.$AGENT"
      print "=== $AFTD_FRONTIER's usage limit: none of its sessions for an hour"
    fi
  elif [[ $AGENT == claude ]] && (( rc )) && [[ -n "$(zsh scripts/claude_model.sh crypto "$OUT")" ]]; then
    print "=== Fable's safeguards refused the session as cryptography: the inbox sessions run on opus for a day"
  fi
} >> "$LOG" 2>&1
# Work still waiting starts the next session now, not at the next half hour
# (on 22 October a session ended 38 s after the check and the inbox waited an
# hour). Only after a session that worked a while, so one that fails at once
# cannot loop; the checks above decide again whether one is due.
if (( $(date +%s) - START >= 600 )); then
  exec {SLOTFD}>&-
  exec "${0:A}"
fi
