#!/bin/bash
# Install (or with --uninstall, remove) a launchd job that runs the daily cycle
# (scripts/daily.sh: Claude Code drives `aftd daily` and takes over from it).
# USER is passed through because Claude Code finds its login in the keychain by it.
#
#   bash scripts/install_daily_launchd.sh            # every day at 08:30
#   bash scripts/install_daily_launchd.sh 21 0       # every day at 21:00
#   bash scripts/install_daily_launchd.sh --uninstall
#
# launchd runs a missed StartCalendarInterval job when the machine wakes, so a
# laptop that was asleep at 08:30 still runs that day. The Python is
# $AFTD_PYTHON if set, otherwise the one `python3` resolves to now.
set -euo pipefail
LABEL=com.aftd.daily
PLIST="$HOME/Library/LaunchAgents/$LABEL.plist"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"

if [[ "${1:-}" == "--uninstall" ]]; then
  launchctl bootout "gui/$(id -u)/$LABEL" 2>/dev/null || true
  rm -f "$PLIST"
  echo "removed $LABEL"
  exit 0
fi

HOUR="${1:-8}"
MINUTE="${2:-30}"
PY="${AFTD_PYTHON:-$(command -v python3)}"
mkdir -p "$(dirname "$PLIST")" "$ROOT/logs"
cat > "$PLIST" <<PLIST
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
  <key>Label</key><string>$LABEL</string>
  <key>ProgramArguments</key>
  <array><string>/bin/zsh</string><string>$ROOT/scripts/daily.sh</string></array>
  <key>EnvironmentVariables</key>
  <dict>
    <key>AFTD_PYTHON</key><string>$PY</string>
    <key>USER</key><string>$USER</string>
    <key>LOGNAME</key><string>$USER</string>
    <key>HOME</key><string>$HOME</string>
  </dict>
  <key>StartCalendarInterval</key>
  <dict><key>Hour</key><integer>$HOUR</integer><key>Minute</key><integer>$MINUTE</integer></dict>
  <key>StandardErrorPath</key><string>$ROOT/logs/daily.launchd.log</string>
  <key>StandardOutPath</key><string>$ROOT/logs/daily.launchd.log</string>
</dict>
</plist>
PLIST
launchctl bootout "gui/$(id -u)/$LABEL" 2>/dev/null || true
launchctl bootstrap "gui/$(id -u)" "$PLIST"
printf 'installed %s: daily at %02d:%02d with %s\n' "$LABEL" "$HOUR" "$MINUTE" "$PY"
echo "log: $ROOT/logs/daily.log   run now: launchctl kickstart gui/$(id -u)/$LABEL"
