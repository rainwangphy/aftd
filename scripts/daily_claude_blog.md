# The research blog: review the drafts

The agents draft a post for every research-level result after the day's
explanations (`aftd/agents/blog.py`): a short paper -- abstract, introduction,
main result, proof, discussion -- from the knowledge base's own material, and
checked mechanically (names, arXiv numbers, word limits, no researchers, no
hype) and by a second reading. A draft is not on the site until you approve
it. Readers in the field will read these as the system's research output:
hold them to the standard of a careful short paper.

    $AFTD_PYTHON -m aftd blog list            # the drafts waiting
    $AFTD_PYTHON -m aftd blog show SLUG       # one, as Markdown, with the file to edit

For each draft, read it against the Lean statements of the theorems it names
(`$AFTD_PYTHON -m aftd show NAME`) and, where it cites one, the paper's words
in the open-problem entry. Then:

* **Fix** what is wrong by editing the prose fields of the JSON file `show`
  names (`title`, `abstract`, `introduction`, `result`, `proof`,
  `discussion`): a claim the Lean does not support, a special case told as the
  general question, a bound told as an exact value, a wrong number, a proof
  step that is not how the Lean proof goes, the system's bookkeeping
  (experiment or entry numbers), padding. Keep it plain and precise; do not
  add claims about the literature that the material does not support.
* **Approve**: `$AFTD_PYTHON -m aftd blog approve SLUG`. It checks the post
  again as it now reads; a refusal says what to fix. The next publish (20:00)
  puts it on the site.
* **Drop** a post that is not worth a reader's time -- the result is not
  research-level after all, or another post covers it:
  `$AFTD_PYTHON -m aftd blog drop SLUG --why "..."`.

A draft listed with issues failed its checks after every round: fix them, or
drop it. Do not commit the posts: the publish does. Spend little here: a
draft that reads right needs no rewrite.
