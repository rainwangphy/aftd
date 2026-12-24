#!/bin/zsh
# Claude Code's proposing session, started by scripts/propose.sh when
# `propose_agent` is "claude". In each area one session poses at most one
# question by scripts/claude_propose.md, and a fresh one looks for reasons to
# drop it by scripts/claude_propose_check.md; what survives is pitched
# (`aftd candidates pitch`: the blind gate, then the Referee). The areas run
# side by side. Files are kept in state/proposing/<day>-<time>/<area>/.
#
#   AFTD_PROPOSE_AREAS  "graphs quantum": these areas, not the next in turn
#   AFTD_PROPOSE_DIR    work here; an area whose question.json is there is not posed again
cd "${0:A:h}/.." || exit 1
ROOT=$PWD
export AFTD_PYTHON="${AFTD_PYTHON:-python3}" AFTD_AGENT=claude
CLAUDE="${AFTD_CLAUDE:-$(command -v claude)}"
[[ -x "$CLAUDE" ]] || { print "propose: no claude"; exit 1 }
MODEL="$(zsh scripts/claude_model.sh)"
AREAS=(${=AFTD_PROPOSE_AREAS:-$("$AFTD_PYTHON" -c "from aftd.pitch import areas_for; from aftd.config import Config; print(*areas_for(Config.load(), '${AFTD_DAY:-$(date +%Y-%m-%d)}'))")})
(( $#AREAS )) || { print "propose: no areas"; exit 1 }
WORK="${AFTD_PROPOSE_DIR:-$ROOT/state/proposing/$(date +%Y-%m-%d-%H%M)}"
mkdir -p "$WORK" && WORK="${WORK:A}" || exit 1

session() {  # PROMPT-FILE TOPIC IN OUT MINUTES
  local p="$(<scripts/$1)"
  p="${p//@AREA@/${2//_/ }}"; p="${p//@TOPIC@/$2}"; p="${p//@ROOT@/$ROOT}"
  p="${p//@IN@/$3}"; p="${p//@OUT@/$4}"
  ( cd "$WORK/$2" && timeout --kill-after=1m "$5m" "$CLAUDE" -p "$p" --model "$MODEL" \
      --allowedTools "Bash" "Read" "Write" "WebSearch" "WebFetch" </dev/null 2>&1 )
}
count() {  # how many questions a file holds; -1 when it is missing or broken
  "$AFTD_PYTHON" -c 'import json,sys
try: d = json.load(open(sys.argv[1])); print(len(d) if isinstance(d, list) else -1)
except (OSError, ValueError): print(-1)' "$1"
}
area() {
  local t=$1 d="$WORK/$1" n
  mkdir -p "$d"
  if [[ ! -f "$d/question.json" ]]; then
    session claude_propose.md $t "" "$d/question.json" 45 > "$d/pose.log"
  fi
  n=$(count "$d/question.json")
  (( n < 0 )) && { print "failed: no question file" > "$d/result"; return }
  (( n == 0 )) && { print "nothing worth asking" > "$d/result"; return }
  session claude_propose_check.md $t "$d/question.json" "$d/pitch.json" 30 > "$d/check.log"
  n=$(count "$d/pitch.json")
  (( n < 0 )) && { print "failed: the check wrote no verdict" > "$d/result"; return }
  (( n == 0 )) && { print "dropped by the check" > "$d/result"; return }
  print "to pitch" > "$d/result"
}

# What the scout has read since goes into the index of asked questions first.
timeout 5m "$AFTD_PYTHON" -m aftd.asked_index add || print "propose: the index of asked questions was not updated"
print "areas: $AREAS ($MODEL), in $WORK"
for t in $AREAS; do area $t & done
wait
FAILED=0
for t in $AREAS; do
  d="$WORK/$t"; r="$(<$d/result)"
  print -- "--- $t: $r"
  for f in pose check; do [[ -f $d/$f.log ]] && tail -n 25 "$d/$f.log"; done
  [[ $r == failed* ]] && (( FAILED++ ))
  # One at a time: the day's caps are counted as each is scored.
  [[ $r == "to pitch" ]] && { "$AFTD_PYTHON" -m aftd candidates pitch "$d/pitch.json" --by claude || (( FAILED++ )) }
done
(( FAILED < $#AREAS ))
