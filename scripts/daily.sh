#!/bin/zsh
# The daily research cycle (`aftd daily`), appended to logs/daily.log.
# Run by launchd once `scripts/install_daily_launchd.sh` has installed it;
# extra arguments go to `aftd daily` (e.g. --no-publish).
cd "${0:A:h}/.." || exit 1
mkdir -p logs
PY="${AFTD_PYTHON:-python3}"
# git and gh for the commit and the site push: launchd's PATH is minimal.
export PATH="/opt/homebrew/bin:/usr/local/bin:$PATH"
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S')"
  "$PY" -m aftd daily "$@"
} >> logs/daily.log 2>&1
