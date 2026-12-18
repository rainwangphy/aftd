#!/bin/zsh
# One Codex session that chooses the problems AFTD campaigns on
# (scripts/codex_campaign_pick.md); it writes
# state/campaigns/candidates-<day>.md, states its best goals and lists them
# in state/campaigns/picks-<day>.json, from which the campaigns start by
# themselves (`campaign_autostart`, kb/campaign.py `adopt`). The scheduler
# runs it when a campaign slot is free and no pick is left
# (`campaign_autopick`, kb/campaign.py `pick_due`); by hand, in the background: `setsid -f zsh scripts/campaign_pick.sh </dev/null`.
#
#   AFTD_PYTHON, AFTD_CODEX as in scripts/inbox_cc.sh
#   FORMAL_CONJECTURES  a checkout of google-deepmind/formal-conjectures
cd "${0:A:h}/.." || exit 1
mkdir -p logs state/campaigns
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
export AFTD_DAY="${AFTD_DAY:-$(date +%Y-%m-%d)}"
export FORMAL_CONJECTURES="${FORMAL_CONJECTURES:-/mnt/raid/data/rainwangphy/formal-conjectures}"
MINUTES="${CAMPAIGN_PICK_MINUTES:-150}"
conf() { "$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().$1)" 2>/dev/null }
CODEX="${AFTD_CODEX:-$(command -v codex)}"
[[ -x "$CODEX" ]] || { print "campaign pick: no codex"; exit 1 }
export CODEX_HOME="$(zsh scripts/codex_account.sh)"  # the first account not at its limit
MODEL="$(conf codex_campaign_model)"; [[ -n "$MODEL" ]] || MODEL="$(conf codex_model)"; EFFORT="$(conf codex_effort)"
LOG="logs/campaign-pick-$AFTD_DAY.log"
# The post-mortems of the campaigns given up, for the session to start from.
"$AFTD_PYTHON" -m aftd campaign postmortem >> "$LOG" 2>&1
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S') campaign pick (codex, $MINUTES min)"
  timeout --kill-after=5m "${MINUTES}m" "$CODEX" --search exec --approve-for-me \
    --add-dir "$FORMAL_CONJECTURES" -c sandbox_workspace_write.network_access=true \
    -c allow_login_shell=false \
    ${EFFORT:+-c} ${EFFORT:+model_reasoning_effort=\"$EFFORT\"} ${MODEL:+-m} ${MODEL:+$MODEL} \
    "$(cat scripts/codex_campaign_pick.md)

\`kill\` is refused in these sessions: poll a job you run in the background with
\`ps -p \$PID\` or its log, not \`kill -0\`." </dev/null 2>&1
  print "=== $(date '+%Y-%m-%d %H:%M:%S') campaign pick exited $?"
} >> "$LOG" 2>&1
# Start what it picked now rather than at the next deepen.
"$AFTD_PYTHON" -m aftd campaign adopt >> "$LOG" 2>&1
"$AFTD_PYTHON" -m aftd inbox deepen >> "$LOG" 2>&1
