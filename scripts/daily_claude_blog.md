# The research blog: review the drafts

The agents draft a post for every research-level result after the day's
explanations (`aftd/agents/blog.py`): a short paper of 2500-4000 words --
abstract, introduction, preliminaries, main result, proof, discussion -- from
the knowledge base's own material, and
checked mechanically (names, arXiv numbers, word limits, no researchers, no
hype) and by a second reading. A draft is not on the site until you approve
it. Readers in the field will read these as the system's research output:
hold them to the standard of a careful short paper.

    $AFTD_PYTHON -m aftd blog list -v         # the drafts waiting: abstract, why research-level
    $AFTD_PYTHON -m aftd blog show SLUG       # one, as Markdown, with the file to edit

**Every research-level result has a post, and a result whose post is not
worth publishing is not research-level.** Dropping a post takes the mark off
its theorems everywhere. The News and the weekly report call a result
research-level only once its post is approved, so review promptly: a draft
still waiting at the 20:00 publish is announced in a later reading. So keep a draft when a researcher in the field would want to read it
and could cite it: a published theorem or claim shown false; a named
conjecture or an open question of a paper settled in general (not one small
case of it); an exact value, a tight bound or a characterization where the
paper had a gap. Drop the rest with `--why` before reading them in full: a
witness for one small case, a counterexample to a side question, a special
case of the paper's own theorem, a result a reader could write down in an
afternoon.

For each draft you keep, read it against the Lean statements of the theorems it names
(`$AFTD_PYTHON -m aftd show NAME`) and, where it cites one, the paper's words
in the open-problem entry. Then:

* **Fix** what is wrong by editing the prose fields of the JSON file `show`
  names (`title`, `abstract`, `introduction`, `result`, `proof`,
  `discussion`): a claim the Lean does not support, a special case told as the
  general question, a bound told as an exact value, a wrong number, a proof
  step that is not how the Lean proof goes, the system's bookkeeping
  (experiment or entry numbers), padding. Keep it plain and precise; do not
  add claims about the literature that the material does not support.
* **Rate** the result. Research-level results differ in weight, and every
  post carries a tier, which `show` prints with the drafter's proposal:
  - `low`: beyond the literature only on a single instance, a finite search,
    one parameter value or one case of an infinite family, by the standard
    method;
  - `medium`: a general statement (a whole infinite family, every n)
    answering a question a recent paper leaves open, or a counterexample with
    a structural reason to a conjecture a paper poses;
  - `top`: settles a named, well-known problem or a paper's central question
    (its main conjecture, not a side remark or an appendix item), or brings a
    method that changes what can be proved -- a result that would lead a
    paper at a leading venue of its field.
    Judge the significance, not who posed the question or when: a
    conjecture of AFTD's own can be top (the user, 2026-12-02: "你要衡量这个
    结果的意义"). Ask what changes once it is known -- for the field, for
    what specialists can prove next. Finishing the remaining cases of a
    formula whose own paper proved most of them changes little and is medium
    (the even-linked double stars, re-rated 2026-12-02: "我们不要放卫星").
  Rate what the Lean proves, not what the post says. When in doubt, take the
  lower tier: drafters overrate, and `top` should be rare. A low result
  still gets its post.
  A `top` from Codex is not published at once: `approve` (or `tier`) hands the
  post to Claude Code for a second check, with your `--tier-why`. Before you
  give it, search the literature for the result and say in `--tier-why` what
  is known and how close.
  Claude Code, on a post Codex rated top: this is the check that matters most.
  Compare the Lean statement word by word with the question it claims to settle
  (the paper's own words), look for a hypothesis or definition that makes it
  trivial or narrower, and judge the significance anew; then approve with the
  tier it deserves, or drop it.
* **Approve**: `$AFTD_PYTHON -m aftd blog approve SLUG --tier T --tier-why "..."`
  (omit both only to keep the drafter's tier unchanged). It checks the post
  again as it now reads (a refusal says what to fix), translates it into
  Chinese and checks the translation; the 20:00 publish puts both
  on the site. You need not read the Chinese. An approved post's tier is
  changed with `aftd blog tier SLUG --tier T --tier-why "..."`.
* **Tweet**: every `top` result gets a tweet, and rating one top (`approve` or
  `tier`) needs it: `--tweet "..."`. The user posts it; you never do. Write it for
  a reader outside the field: one sentence on the question in everyday terms, one
  on what is now proved, and what Lean checked when part of the argument is not in
  Lean. Say the exact scope (for large n, in the plane, up to a constant), name the
  source as arXiv:NNNN.NNNNN, and claim no more than the post. No link (the post's
  is added), no LaTeX, no hashtags, no @names, no "breakthrough" or "first". It has
  255 characters. `aftd blog tweet SLUG --tweet "..."` replaces one.
* **Drop** a post that is not worth a reader's time -- the result is not
  research-level after all (the drop un-marks it), or another post covers it:
  `$AFTD_PYTHON -m aftd blog drop SLUG --why "..."`.

A draft listed with issues failed its checks after every round: fix them, or
drop it. Do not commit the posts: the publish does. Spend little here: a
draft that reads right needs no rewrite.
