#!/usr/bin/env zsh
# The consistency checks (aftd/checks.py), hourly from the scheduler lane:
# logs/checks-<day>.md lists what ran and left nothing behind.
cd "${0:A:h}/.." || exit 1
exec "${AFTD_PYTHON:-python3}" -m aftd check --write
