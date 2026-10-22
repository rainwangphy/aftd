#!/usr/bin/env zsh
# The site's status page (platform/web: status/) reads status.json from the
# public repository's `status` branch. The scheduler lane runs this every
# `status_minutes`: write the file (aftd/status.py: no names, no costs) and
# force-push it as the branch's only commit, so the branch keeps no history
# and the site's own build, which runs on `main`, never notices.
cd "${0:A:h}/.." || exit 1
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
DIR=state/status-branch
mkdir -p $DIR
"$AFTD_PYTHON" -m aftd live --out $DIR/status.json || exit 1
URL="$(git -C ../aftd-platform remote get-url origin 2>/dev/null)"
[[ -n "$URL" ]] || { print "status: no public repository at ../aftd-platform"; exit 1; }
cd $DIR || exit 1
rm -rf .git
git init -q -b status
git add status.json
git -c user.name="AFTD status" -c user.email="status@aftd.invalid" \
    commit -q -m "status $(date '+%Y-%m-%d %H:%M')" || exit 1
timeout 60 git push -q -f "$URL" status:status 2>&1 | tail -2
