#!/bin/zsh
# The reuse sweep (aftd/cli.py `cmd_reuse`, kb/knowledge_base.py
# `reuse_sweep`): the theorems proved in the last `reuse_sweep_hours` are tried
# on the similar statements still to prove; one they close is proved by them.
# Run by the scheduler; one at a time (the lock logs/.reuse.lock).
cd "${0:A:h}/.." || exit 1
mkdir -p logs
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
exec {LOCKFD}>logs/.reuse.lock
flock -n $LOCKFD || exit 0
HOURS="$("$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().reuse_sweep_hours)" 2>/dev/null)"
{
  print "=== $(date '+%Y-%m-%d %H:%M:%S') reuse sweep (${HOURS:-3} h)"
  nice -n 19 "$AFTD_PYTHON" -m aftd reuse --hours "$(( ${HOURS:-3} + 0.5 ))"
} >> "logs/reuse-$(date +%Y-%m-%d).log" 2>&1
