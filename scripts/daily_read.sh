#!/bin/zsh
# The agents' reading, an hour before the day's Claude Code run
# (scripts/daily_cc.sh): it needs no Lean and takes most of an hour, so the
# open-problem list is ready when Claude Code starts. Claude Code's own step
# `read` runs again later and takes only the papers this one could not see
# yet -- arXiv may not have announced the day's papers by then. Scheduled by
# `scripts/install_daily_cron.sh`; steps' output goes to logs/daily.log.
cd "${0:A:h}/.." || exit 1
mkdir -p logs
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
export AFTD_DAY="$(date +%Y-%m-%d)"
export AFTD_QUESTIONS_BY=claude
zsh scripts/daily.sh --step sync
zsh scripts/daily.sh --step read
