#!/bin/zsh
# Research compounding (aftd/kb/followup.py): one Codex session on the result
# whose follow-up is due -- its technique note in state/techniques/, the
# follow-up questions stated in the knowledge base and ranked in
# state/campaigns/followups-<slug>.json, from which the campaigns start.
# The scheduler runs it (`followup_per_day`); by hand, in the background:
# `setsid -f zsh scripts/followup.sh </dev/null`.
#
#   AFTD_PYTHON, AFTD_CODEX as in scripts/inbox_cc.sh
cd "${0:A:h}/.." || exit 1
mkdir -p logs state/techniques state/campaigns
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
export AFTD_DAY="${AFTD_DAY:-$(date +%Y-%m-%d)}"
MINUTES="${FOLLOWUP_MINUTES:-150}"
conf() { "$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().$1)" 2>/dev/null }
CODEX="${AFTD_CODEX:-$(command -v codex)}"
[[ -x "$CODEX" ]] || { print "followup: no codex"; exit 1 }
export CODEX_HOME="$(zsh scripts/codex_account.sh)"  # the first account not at its limit
LOG="logs/followup-$AFTD_DAY.log"
# Codex at its usage limit: try at the next hour, without spending a try.
LIM=logs/.inbox-cc.limited.codex
if [[ -e $LIM ]] && (( $(date +%s) - $(stat -c %Y $LIM) < 3600 )); then
  print "=== $(date '+%Y-%m-%d %H:%M:%S') followup: Codex at its usage limit" >> "$LOG"; exit 0
fi
exec 9>logs/.followup.lock
flock -n 9 || exit 0
SLUG="$("$AFTD_PYTHON" -m aftd followup next --mark 2>/dev/null)" || exit 0
[[ -n "$SLUG" ]] || exit 0
MODEL="$(conf codex_campaign_model)"; [[ -n "$MODEL" ]] || MODEL="$(conf codex_model)"
EFFORT="$(conf codex_effort)"
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S') followup $SLUG (codex${MODEL:+ $MODEL}, $MINUTES min)"
  AFTD_SESSION_TAG="followup-$SLUG" timeout --kill-after=5m "${MINUTES}m" "$CODEX" --search exec --approve-for-me \
    -c sandbox_workspace_write.network_access=true -c allow_login_shell=false \
    ${EFFORT:+-c} ${EFFORT:+model_reasoning_effort=\"$EFFORT\"} ${MODEL:+-m} ${MODEL:+$MODEL} \
    "$(sed "s/\$SLUG/$SLUG/g" scripts/codex_followup.md)

\`kill\` is refused in these sessions: poll a job you run in the background with
\`ps -p \$PID\` or its log, not \`kill -0\`." </dev/null 2>&1
  print "=== $(date '+%Y-%m-%d %H:%M:%S') followup $SLUG exited $?"
} >> "$LOG" 2>&1
"$AFTD_PYTHON" -m aftd followup index >> "$LOG" 2>&1
"$AFTD_PYTHON" -m aftd campaign adopt >> "$LOG" 2>&1
"$AFTD_PYTHON" -m aftd inbox deepen >> "$LOG" 2>&1
