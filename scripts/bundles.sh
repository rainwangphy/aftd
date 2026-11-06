#!/usr/bin/env zsh
# The REPL's preload bundles (aftd/lean/bundles.py), hourly from the scheduler
# lane: the proved nodes old enough are compiled into new bundles, on the
# daemon's cores at the lowest priority. Nothing to do most hours.
cd "${0:A:h}/.." || exit 1
PY="${AFTD_PYTHON:-python3}"
export PATH="$HOME/.elan/bin:$PATH"
CORES="$("$PY" -m aftd daemon cores 2>/dev/null)"
PIN=()
[[ -n "$CORES" ]] && command -v taskset >/dev/null && PIN=(taskset -c "$CORES")
print "=== $(date '+%Y-%m-%d %H:%M:%S') bundles"
exec "${PIN[@]}" nice -n 19 "$PY" -m aftd bundles build
