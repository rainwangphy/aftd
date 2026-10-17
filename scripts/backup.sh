#!/bin/zsh
# Back up what cannot be rebuilt from git, to the data disk. Scheduled by cron
# every 6 hours (crontab: `# aftd backup`).
#
# - the knowledge base (state/kb.sqlite3: nodes, memory, attempts, threads,
#   open problems), via sqlite's online backup, gzipped and timestamped. Kept:
#   every copy of the last 3 days, then the first of each day for 90 days.
# - small state files, the untracked config, the paper corpus, the logs and
#   the Lean sources, mirrored WITHOUT --delete: a file deleted here by
#   mistake stays in the mirror.
#
#   zsh scripts/backup.sh [DEST]     default /mnt/raid/data/rainwangphy/aftd-backups

cd "${0:A:h}/.." || exit 1
DEST="${1:-/mnt/raid/data/rainwangphy/aftd-backups}"
NAME="$(basename "$PWD")"
STAMP="$(date +%Y%m%d-%H%M)"
mkdir -p "$DEST/$NAME/kb" "$DEST/$NAME/files" || exit 1

# Python's sqlite3 (cron's PATH has no sqlite3 binary): the online backup API,
# waiting out the daemon's writes, then an integrity check.
tmp="$DEST/$NAME/kb/.kb-$STAMP.sqlite3"
if python3 - state/kb.sqlite3 "$tmp" <<'PY'
import sqlite3, sys
src = sqlite3.connect(f"file:{sys.argv[1]}?mode=ro", uri=True, timeout=300)
dst = sqlite3.connect(sys.argv[2])
src.backup(dst)
ok = dst.execute("PRAGMA integrity_check").fetchone()[0] == "ok"
dst.close()
src.close()
sys.exit(0 if ok else 1)
PY
then
  gzip -c "$tmp" > "$DEST/$NAME/kb/kb-$STAMP.sqlite3.gz.part" \
    && mv "$DEST/$NAME/kb/kb-$STAMP.sqlite3.gz.part" "$DEST/$NAME/kb/kb-$STAMP.sqlite3.gz"
  print "$(date '+%F %T') kb backed up: kb-$STAMP.sqlite3.gz"
else
  print "$(date '+%F %T') ERROR: kb backup failed or did not pass integrity_check"
fi
rm -f "$tmp"

rsync -a --exclude '*.sqlite3*' state/ "$DEST/$NAME/files/state/"
for f in aftd.config.json; do [[ -f $f ]] && cp -p "$f" "$DEST/$NAME/files/"; done
for d in papers logs lean/AFTD; do
  [[ -d $d ]] && mkdir -p "$DEST/$NAME/files/$d" && rsync -a "$d/" "$DEST/$NAME/files/$d/"
done

# Thin the knowledge-base copies.
python3 - "$DEST/$NAME/kb" <<'EOF'
import re, sys, time
from pathlib import Path
d = Path(sys.argv[1]); now = time.time(); seen = set()
for f in sorted(d.glob("kb-*.sqlite3.gz")):
    m = re.match(r"kb-(\d{8})-(\d{4})", f.name)
    if not m:
        continue
    age = (now - f.stat().st_mtime) / 86400
    day = m.group(1)
    if age <= 3:
        continue
    if age <= 90 and day not in seen:
        seen.add(day)
        continue
    f.unlink()
EOF
