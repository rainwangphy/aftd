#!/usr/bin/env zsh
# The model a Claude Code session runs on: $AFTD_CLAUDE_MODEL when set, else
# Fable (the user, 2026-11-19), else Opus while Fable's own usage limit holds.
#
#   scripts/claude_model.sh            print the model to use
#   scripts/claude_model.sh note FILE  FILE is a session's output: if it hit a
#                                      model's limit ("You've hit your Fable
#                                      limit · resets Nov 25, 2am (...)"),
#                                      keep the reset time in
#                                      logs/.claude-limit.<model>; prints the
#                                      model, nothing if no limit was hit.
# Fable hit its weekly limit on 2026-11-19 and both sessions after it exited 1.
cd "${0:A:h}/.." || exit 1
if [[ "$1" == note ]]; then
  line="$(tail -n 60 "$2" 2>/dev/null | grep -oiE "hit your [A-Za-z]+ limit[^(]*" | tail -1)"
  [[ -n "$line" ]] || exit 0
  model="${${(L)line#hit your }%% *}"
  [[ "$model" == usage ]] && exit 0   # the account's own limit, not one model's
  when="$(print -r -- "$line" | sed -nE 's/.*resets ([^,(]*),? *([0-9:apm]*).*/\1 \2/p')"
  until=$(date -d "$when" +%s 2>/dev/null)
  [[ -n "$until" ]] && (( until < $(date +%s) )) && until=$(date -d "$when next year" +%s 2>/dev/null)
  [[ -n "$until" ]] || until=$(( $(date +%s) + 86400 ))
  print $until > "logs/.claude-limit.$model"
  print $model
  exit 0
fi
[[ -n "$AFTD_CLAUDE_MODEL" ]] && { print -r -- "$AFTD_CLAUDE_MODEL"; exit 0 }
f=logs/.claude-limit.fable
if [[ -f $f ]] && (( $(cat $f) > $(date +%s) )); then print opus; else print fable; fi
