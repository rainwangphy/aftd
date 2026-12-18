#!/bin/zsh
# The improver (aftd/improve.py; RSI loop L3), once a week: the current
# prover policy's dev run on the bench, a Codex session writing one candidate
# (scripts/codex_improve.md), the candidate's dev run, and -- when it wins --
# both policies on the held-out test split and the promotion. Runs for many
# hours (each bench run is hours of Lean); by hand, in the background:
# `setsid -f zsh scripts/improve.sh </dev/null`.
cd "${0:A:h}/.." || exit 1
mkdir -p logs state/improve
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/usr/local/bin:$PATH"
export AFTD_PYTHON="${AFTD_PYTHON:-python3}"
export AFTD_DAY="${AFTD_DAY:-$(date +%Y-%m-%d)}"
LOG="logs/improve-$AFTD_DAY.log"
exec 9>logs/.improve.lock
flock -n 9 || { print "improve: one already runs" >> "$LOG"; exit 0 }
A() { "$AFTD_PYTHON" -m aftd "$@" }
conf() { "$AFTD_PYTHON" -c "from aftd.config import Config; print(Config.load().$1)" 2>/dev/null }
SUITE="$(conf improve_suite)"; W="$(conf improve_workers)"
D="state/improve/$AFTD_DAY"; mkdir -p "$D"
say() { print "=== $(date '+%Y-%m-%d %H:%M:%S') $*" >> "$LOG" }
bench() {  # bench SPLIT TAG POLICYFILE; a run of the same tag in progress is waited for
  while pgrep -f "aftd bench run.*--tag $2( |\$)" >/dev/null; do sleep 600; done
  A improve complete "$2" && return 0
  A bench run --suite "$SUITE" --split "$1" --tag "$2" --system "$3" --workers "$W" >> "$LOG" 2>&1
}
A improve current > "$D/current.md"
H="$(A improve hash)"
BASE_DEV="$(A improve tag dev)"
if ! A improve complete "$BASE_DEV"; then
  say "dev run of the current policy $H ($BASE_DEV)"
  bench dev "$BASE_DEV" "$D/current.md"
  A improve complete "$BASE_DEV" || { say "the current policy's dev run did not finish"; exit 1 }
fi
A improve register dev "$BASE_DEV"

CODEX="${AFTD_CODEX:-$(command -v codex)}"
[[ -x "$CODEX" ]] || { say "no codex"; exit 1 }
export CODEX_HOME="$(zsh scripts/codex_account.sh)"  # the first account not at its limit
MODEL="$(conf codex_model)"; EFFORT="$(conf codex_effort)"
say "candidate session (codex${MODEL:+ $MODEL}) on $BASE_DEV"
AFTD_SESSION_TAG="improve-$AFTD_DAY" timeout --kill-after=5m 120m "$CODEX" exec --approve-for-me \
  -c allow_login_shell=false \
  ${EFFORT:+-c} ${EFFORT:+model_reasoning_effort=\"$EFFORT\"} ${MODEL:+-m} ${MODEL:+$MODEL} \
  "$(sed -e "s|\$DIR|$D|g" -e "s|\$BASE|$BASE_DEV|g" scripts/codex_improve.md)" </dev/null >> "$LOG" 2>&1
CAND="$D/prover_system.md"
[[ -s "$CAND" ]] || { say "no candidate written"; A improve log "$AFTD_DAY: no candidate written"; exit 0 }
if ! A improve check "$CAND" >> "$LOG" 2>&1; then
  A improve log "$AFTD_DAY: candidate refused: $(A improve check "$CAND" 2>&1 | tail -1)"; exit 0
fi
CAND_DEV="cand-$AFTD_DAY-dev"
say "dev run of the candidate ($CAND_DEV)"
bench dev "$CAND_DEV" "$CAND"
V="$(A improve verdict dev "$BASE_DEV" "$CAND_DEV" 2>&1)"; OK=$?
say "$V"
if (( OK != 0 )); then
  A improve log "$AFTD_DAY: kept $H; candidate $V ($(head -1 "$D/rationale.md" 2>/dev/null))"; exit 0
fi
BASE_TEST="$(A improve tag test)"
if ! A improve complete "$BASE_TEST"; then
  say "test run of the current policy ($BASE_TEST)"; bench test "$BASE_TEST" "$D/current.md"
fi
A improve register test "$BASE_TEST"
CAND_TEST="cand-$AFTD_DAY-test"
say "test run of the candidate ($CAND_TEST)"; bench test "$CAND_TEST" "$CAND"
T="$(A improve verdict test "$BASE_TEST" "$CAND_TEST" 2>&1)"; OK=$?
say "$T"
if (( OK != 0 )); then
  A improve log "$AFTD_DAY: kept $H; candidate won dev ($V) but not test ($T)"; exit 0
fi
A improve promote "$CAND" "$AFTD_DAY: $V; $T; $(head -1 "$D/rationale.md" 2>/dev/null)" >> "$LOG" 2>&1
NEW="$(A improve hash)"
A improve register dev "$CAND_DEV"   # the promoted policy's runs are the candidate's
A improve register test "$CAND_TEST"
say "promoted $NEW"
