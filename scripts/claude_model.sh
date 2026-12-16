#!/usr/bin/env zsh
# The model a Claude Code session runs on: $AFTD_CLAUDE_MODEL when set, else
# Fable (the user, 2026-11-19), else Opus while Fable's own usage limit holds.
#
#   scripts/claude_model.sh            print the model to use
#   scripts/claude_model.sh inbox      the same for an inbox session: Opus also
#                                      for a day after Fable refused one as
#                                      cryptography (logs/.claude-crypto)
#   scripts/claude_model.sh crypto FILE  FILE is a session's output: if Fable's
#                                      safeguards ended it as `[cryptanalysis]`
#                                      (finite-field codes, say), start that
#                                      day and print opus; else print nothing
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
  # Any other word ("usage", "weekly", "session") is the account's own limit, not
  # one model's: the caller waits an hour ("weekly" passed for a model on 2026-12-15).
  [[ "$model" == (fable|opus|sonnet|haiku) ]] || exit 0
  when="$(print -r -- "$line" | sed -nE 's/.*resets ([^,(]*),? *([0-9:apm]*).*/\1 \2/p')"
  until=$(date -d "$when" +%s 2>/dev/null)
  [[ -n "$until" ]] && (( until < $(date +%s) )) && until=$(date -d "$when next year" +%s 2>/dev/null)
  [[ -n "$until" ]] || until=$(( $(date +%s) + 86400 ))
  print $until > "logs/.claude-limit.$model"
  print $model
  exit 0
fi
# On 2026-12-16 nine sessions in a row ended so, the same items put back each time.
if [[ "$1" == crypto ]]; then
  end="$(tail -n 40 "$2" 2>/dev/null)"
  print -r -- "$end" | grep -q "^API Error: Fable .*safeguards flagged" || exit 0
  print -r -- "$end" | grep -qF '`[cryptanalysis]`' || exit 0
  print $(( $(date +%s) + 86400 )) > logs/.claude-crypto
  print opus
  exit 0
fi
[[ -n "$AFTD_CLAUDE_MODEL" ]] && { print -r -- "$AFTD_CLAUDE_MODEL"; exit 0 }
f=logs/.claude-crypto
if [[ "$1" == inbox && -f $f ]] && (( $(cat $f) > $(date +%s) )); then print opus; exit 0; fi
f=logs/.claude-limit.fable
if [[ -f $f ]] && (( $(cat $f) > $(date +%s) )); then print opus; else print fable; fi
