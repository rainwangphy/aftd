#!/usr/bin/env zsh
# Which Codex account a session runs on. `codex_homes` in the config lists
# CODEX_HOME folders, each logged in to its own account
# (`CODEX_HOME=~/.codex-academic codex login --device-auth`); empty means
# ~/.codex alone. A session runs on the first one not at its usage limit this
# hour, so when one account runs out the next takes over (the user,
# 2026-12-18: "codex会用超 我其实还有个学术账号").
#
#   codex_account.sh          print the CODEX_HOME to use
#   codex_account.sh hit DIR  DIR's account hit its limit: it sits out an hour;
#                             with no account left, Codex itself does, as
#                             before (logs/.inbox-cc.limited.codex)
cd "${0:A:h}/.." || exit 1
HOMES=(${(f)"$("${AFTD_PYTHON:-python3}" -c "import os
from aftd.config import Config
for h in Config.load().codex_homes: print(os.path.expanduser(h))" 2>/dev/null)"})
(( $#HOMES )) || HOMES=("$HOME/.codex")
name() { print -r -- "${${1:t}#.}" }  # ~/.codex-academic -> codex-academic
out() { [[ -n "$(find "logs/.codex-limited.$(name $1)" -mmin -60 2>/dev/null)" ]] }
case $1 in
  hit)
    [[ -n $2 ]] && touch "logs/.codex-limited.$(name $2)"
    for h in $HOMES; do
      out $h || { print "Codex account $(name $2) at its usage limit: the next sessions run on $(name $h)"; exit 0 }
    done
    touch logs/.inbox-cc.limited.codex
    print "Codex's usage limit on every account: none of its sessions for an hour" ;;
  *)
    for h in $HOMES; do out $h || { print -r -- $h; exit 0 }; done
    print -r -- $HOMES[1] ;;
esac
