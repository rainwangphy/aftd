#!/bin/zsh
# Long computations (aftd/kb/jobs.py): starts the queued jobs the slots allow,
# each detached (`aftd jobs exec J-n`). Run by the scheduler every ten minutes.
cd "${0:A:h}/.." || exit 1
mkdir -p logs
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
exec {LOCKFD}>logs/.jobs.lock
flock -n $LOCKFD || exit 0
"$AFTD_PYTHON" -m aftd jobs run >> "logs/jobs-$(date +%Y-%m-%d).log" 2>&1
