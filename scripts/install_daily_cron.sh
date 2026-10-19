#!/bin/bash
# Install (or with --uninstall, remove) a cron job that runs the daily cycle on
# a Linux server: one Claude Code session drives the day and fixes what breaks
# (scripts/daily_cc.sh). The macOS counterpart is
# scripts/install_daily_launchd.sh. Only this checkout's line in the user's
# crontab is touched; the other lines are kept. Install it from a checkout of
# master used for nothing else: Claude Code commits its fixes there. A second
# job an hour earlier has the agents read the day's papers
# (scripts/daily_read.sh), so the list is ready when Claude Code starts.
#
#   bash scripts/install_daily_cron.sh            # every day at 11:30
#   bash scripts/install_daily_cron.sh 21 0       # every day at 21:00
#   bash scripts/install_daily_cron.sh --uninstall
#
# The time is the server's local time zone. Unlike launchd, cron does not run a
# missed job later: if the server is down at 11:30 that day is skipped. The
# Python is $AFTD_PYTHON if set, otherwise the one `python3` resolves to now;
# Claude Code is $AFTD_CLAUDE if set, otherwise `claude` on PATH now, and it
# finds its login in $CLAUDE_CONFIG_DIR as set now (cron does not read
# ~/.bashrc).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TAG="# aftd-daily $ROOT"
READ_TAG="# aftd-read $ROOT"

current() { crontab -l 2>/dev/null | grep -vF -e "$TAG" -e "$READ_TAG" || true; }

if [[ "${1:-}" == "--uninstall" ]]; then
  current | crontab -
  echo "removed the aftd daily cron job for $ROOT"
  exit 0
fi

HOUR="${1:-11}"
MINUTE="${2:-30}"
PY="${AFTD_PYTHON:-$(command -v python3)}"
CLAUDE="${AFTD_CLAUDE:-$(command -v claude || true)}"
mkdir -p "$ROOT/logs"
ENV="AFTD_PYTHON=$PY"
[[ -n "$CLAUDE" ]] && ENV="$ENV AFTD_CLAUDE=$CLAUDE"
[[ -n "${CLAUDE_CONFIG_DIR:-}" ]] && ENV="$ENV CLAUDE_CONFIG_DIR=$CLAUDE_CONFIG_DIR"
LINE="$MINUTE $HOUR * * * cd $ROOT && $ENV /usr/bin/env zsh scripts/daily_cc.sh >> logs/daily.cron.log 2>&1 $TAG"
READ_HOUR=$(( (10#$HOUR + 23) % 24 ))
READ_LINE="$MINUTE $READ_HOUR * * * cd $ROOT && AFTD_PYTHON=$PY /usr/bin/env zsh scripts/daily_read.sh >> logs/daily.cron.log 2>&1 $READ_TAG"
{ current; echo "$READ_LINE"; echo "$LINE"; } | crontab -
printf 'installed: daily at %02d:%02d (%s) with %s\n' "$HOUR" "$MINUTE" "$(date +%Z)" "$PY"
printf 'the agents read the papers an hour earlier, at %02d:%02d\n' "$READ_HOUR" "$MINUTE"
echo "Claude Code: ${CLAUDE:-none, agents only}"
echo "logs: $ROOT/logs/daily-cc-<day>.log (Claude Code), $ROOT/logs/daily.log (steps)"
