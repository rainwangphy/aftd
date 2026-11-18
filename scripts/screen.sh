#!/usr/bin/env zsh
# The screen of the open problems (aftd/kb/screen.py), hourly from the
# scheduler lane while `screen_per_hour` > 0: `screen_workers` processes
# share the hour's problems, then the hits get their sprint items. One pass
# at a time (logs/.screen.lock); logs/screen-<day>.log.
cd "${0:A:h}/.." || exit 1
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/usr/local/bin:$PATH"
PY="${AFTD_PYTHON:-python3}"
conf() { "$PY" -c "from aftd.config import Config; print(Config.load().$1)" 2>/dev/null }
N="$(conf screen_per_hour)"; W="$(conf screen_workers)"
(( N > 0 && W > 0 )) || exit 0
LOG="logs/screen-$(date +%Y-%m-%d).log"
exec 9>logs/.screen.lock
flock -n 9 || { print "$(date '+%H:%M:%S') screen: the last pass still runs" >> "$LOG"; exit 0 }
for i in {0..$((W - 1))}; do
  nice -n 10 "$PY" -m aftd screen run --limit $(( (N + W - 1) / W )) --shard "$i/$W" >> "$LOG" 2>&1 &
done
wait
"$PY" -m aftd screen promote >> "$LOG" 2>&1
