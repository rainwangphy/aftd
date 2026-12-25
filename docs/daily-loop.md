# The daily loop

## The daily loop: read papers → Lean → prove → explain → website

`aftd daily` (`aftd/daily.py`) is one day's research loop, with each agent doing the part it does in the main loop:

1. **Read**: the Proposer's scout reads the day's new papers and records open problems in the list (see "Results board" below).
2. **Turn into Lean**: the Proposer picks the most promising not-yet-formalized `daily_formalize` entries from the list
   (by tractability × interest) and writes each one as Lean: **the problem itself** (`open_problem_role:
   statement`; if the evidence says it is false, write the counter-statement `negation`), plus 1–4 **partial results that can be proved right now**
   (small cases, special cases, one direction), linked with `depends_on`. As usual they pass the Lean type check, the naming rules, and the
   two-way round-trip check. If a faithful formalization really cannot be written, the Proposer calls `report_unformalizable` to say what is missing,
   and this entry is not attempted again; entries where two attempts both left no main statement are not attempted again either. In addition, as in `aftd run`, the Proposer
   **starts from the existing knowledge base** and proposes `daily_kb_proposals` batches of new statements (generalizations, converses, the next
   case). Statements that are not proved still enter the knowledge base, just marked as unproved.

   **One queue, two hands**: the open problems and paper results on the list are the same queue of items awaiting a statement.
   Claude Code (daily step 2) picks first, running `aftd problems stating start|done` at the start and end;
   the daemon's formalize lane (`formalize_lane`, the main lane's model, capped by `formalize_cost_usd`) waits
   while CC is picking, and afterwards takes only the items CC has already looked at and not written: for open problems it writes only the statement (and provable
   partials), for paper results it writes the statement, with the paper's proof idea serving as the prover's plan. Both sides write the same links and pass the same
   checks; the node's `origin` says who wrote it, and the daily report lists separately how many CC and the agents each wrote. The main lane therefore only proves.

   **New questions**: the Proposer poses questions starting from the knowledge base, and those the Referee approves go into candidates (`aftd candidates`),
   which CC reviews in step 3: adopted ones go into the open problem list (and are then written as Lean by the queue above), unwanted ones are discarded with a stated reason.

   **Without CC**: with `claude_code: false` the agents do everything: the formalize lane does not wait for CC, questions the Referee approves
   go straight into the list, all proofs CC held are handed back to the agents, and `scripts/daily_cc.sh` does nothing.
3. **Manager review**: new declarations first pass triage, and unfaithful, trivial, or duplicate ones are rejected before any proving effort is spent (for a **fresh**
   formalization of a list problem the Manager may reject; an open problem marked by a maintainer can still only be parked).
4. **Prove**: the Prover picks statements to prove from the **whole ready queue**: those proposed today first, the rest in the scheduler's order
   (ordinary statements before open problems, fewer failures first, higher interest first), and when stuck hands off to the Manager to split into lemmas as usual.
   **Only what Lean accepts is marked proved**; what is not proved stays in the knowledge base marked as unproved (on the website's Knowledgebase page
   shown as dashed cards with "not yet proved", and filterable with "Not yet proved"), and work continues afterwards. Reading papers and posing
   statements use at most `daily_formalize_share` (0.4) of the day's budget, and the rest is left for proving and explaining.
5. **Explain**: the Interpreter writes an explanation for each theorem proved today (stored in `meta.interpretation`, shown on the website).
6. **Publish**: write one `daily` news entry for the day into `platform/web/news.json` (what was proved, what is still open,
   which papers it came from; declarations listed as proved must be Lean-verified, otherwise the site build fails), commit only **the files this
   run produced** (new Lean modules, news, the list; `AFTD.lean` only if all the modules it imports are already in the knowledge base),
   push to master, then `scripts/publish.py --push` updates the website.

**Division of labor by capability: the resident daemon and the frontier agents.** On the server a day is not one run but several resident processes
(`aftd/daemon.py`, cron runs `aftd daemon ensure` every 5 minutes), each a lane:

| lane | What it does |
|---|---|
| gemini | The cheap-model Prover proves one after another from the ready queue, and the Manager splits what it cannot prove; if splitting does not help, it goes to the frontier agents' inbox |
| deepseek | Proves likewise, with deepseek-flash, runs only during DeepSeek's off-peak pricing hours, with its own budget cap |
| formalize | Writes the open problem list and paper results as Lean statements; what it cannot write goes to the inbox |
| scheduler | Keeps only the clock, calls no model and runs no Lean: reads papers once a day at 10:30 (`read_at`), opens frontier-agent sessions every half hour (`scripts/inbox_cc.sh`), and publishes at 20:00 (news, commit, push, website, explanations; plus the weekly report on Sundays) |

Each lane has a daily spending cap (`daemon_cost_usd` etc., recorded on disk and not reset by a restart), and runs at the lowest priority on the
`daemon_cores` cores that are idlest on the machine. Work after 20:00 counts toward the next day; each lane restarts with that day's code after finishing the item in hand.

**The frontier agents' inbox (`aftd/kb/inbox.py`).** What the agents cannot do (entries for which two attempts did not produce a faithful statement,
statements still unprovable after splitting, new questions approved by the Referee, blogs awaiting review, the day's research threads and question posing) is each an item in the inbox,
with what the agents tried and why it was handed up. `scripts/inbox_cc.sh` opens sessions every half hour, at most `cc_parallel`
at once, with the k-th slot using the k-th agent in `cc_agents`:

- **Claude Code** (`claude -p`) does everything in the inbox during `cc_hours` (11:30–19:30), and only urgent items at other times;
- **Codex** (`codex exec`, model `codex_model`, effort `codex_effort`, speed `codex_service_tier`) has its own quota and works per `codex_hours`
  (all day by default). It runs in Codex's workspace-write sandbox (network on, Lean's IR directory writable),
  with operations outside the sandbox handed to Codex's automatic review (`--approve-for-me`); `.codex/rules/frontier.rules`
  forbids force push, history rewriting, `rm -r`, `kill`, `sudo`, and the publish step.

With `claude_checks_only`, Codex does all of this and Claude Code only checks: a result Codex rates `top` is
published as such only after Claude Code's own review; a failed publish and a question to review, which Codex may
not take, are also Claude Code's. So that the daily release never waits for Codex, Claude Code also reviews the posts
when Codex is at its usage limit, or when one has waited `claude_review_after_hours` (2). `codex_deep_parallel` caps how many deep items are worked at once before a Codex
session turns to the other items. Codex may run on several accounts: `codex_homes` lists CODEX_HOME folders, each logged in
on its own, and a session runs on the first one not at its usage limit (`scripts/codex_account.sh`); Codex counts as
at its limit only when every account is.

With `claude_deep`, Claude Code stands in for Codex (both accounts out of quota, say): it does the whole inbox, the deep items
included. `cc_agents` and `cc_parallel` set how many sessions, `claude_model` and `claude_effort` what they run on.

A session takes items one by one with `aftd inbox next` (urgent first, the rest by value), marks them `done` when finished, and when it cannot do one it
`return`s it with the reason (proof problems go back to the agents, and after 14 days are retried together with those the agents gave up on). If the code is broken, fix it, run the tests, and
commit it separately to master. When an agent reaches its quota limit, only that agent is stopped for an hour. What it adds to the knowledge base is recorded as
`operator:claude` or `operator:codex`.

**The deep queue (Codex only).** A paper's own open conjectures, and the case it leaves behind, are out of reach of the agents and are
parked as soon as stated; previously they never got a single proof attempt. Now they go into the inbox as `deep` items (`aftd inbox deepen` tops up
`codex_deep_open` entries, ranked by value × tractability), taken only by Codex, ahead of its other items. Each gets up to
`codex_deep_minutes` (180) minutes at a time (Codex's session itself is `codex_session_minutes`, 300 minutes),
and the rules are in `scripts/codex_deep.md`: first read what is known and earlier attempts, compute small cases and look for counterexamples, split into lemmas (easy ones are handed to
the agents' lanes to prove in parallel), and newly proved cases become results of their own. If it cannot finish it `return`s with the route and the sticking point written down, and the statement
stays parked; at most `codex_deep_sessions` (3) times for the same item, `codex_deep_retry_days` (3) days apart, with the next one continuing from
the previous one's notes. Unit tests: `tests/test_deep.py`.

**Offline builds are merged.** A proof only counts once its module passes `lake build`, and every freshly started `lean` has to
load Mathlib (several minutes on this machine). All lanes share one build lock, so the modules waiting for the lock are built together: the one that gets
the lock runs a single `lake build` on all the modules in the queue, and lake compiles in parallel (one module takes 243 seconds, three together 205 seconds),
and if the whole batch fails they are built one by one, each module's verdict counting only for itself (`LeanEnv.lake_build_batched`).

Without frontier agents (`claude_code: false`) the agents do everything: nothing is handed up, and questions the Referee approves are
adopted directly. Without the daemon, `scripts/daily.sh` runs a day in steps the old way (`--step read|prove|publish|…`),
and `scripts/daily_cc.sh` lets one Claude Code session drive those steps. Unit tests: `tests/test_daily.py`,
`tests/test_daemon.py`, `tests/test_inbox.py`.

**Research threads (`aftd/kb/threads.py`).** There are new papers every day, and a hard problem that needs several days, once written as Lean and left to a frontier agent,
is pushed out by new papers the next day and no one touches it again. A research thread is sustained investment in such a problem:
a goal (an unproved theorem in the knowledge base) plus a log. Each day's due threads are each an item in the frontier-agent inbox (rules in `scripts/daily_claude_threads.md`):
`aftd thread today` gives the threads due today (the longest-untouched first, `thread_per_day` per day), each with its goal,
log, ladder (the proved and unproved statements below the goal, plus the statements newly added for this thread carrying `"thread": "RT-n"`),
and the proof attempts and experiments in memory; work continues from the `next` of the last log, and when done it must run `aftd thread log RT-n --tried
--found --next`. Whether there is progress is decided not by how the log is written but by the knowledge base: after `thread_stall_sessions` (3) consecutive sessions in which
no statement is proved, the thread is automatically paused, giving its place to other problems (`resume` requires a reason); when the goal is proved or
refuted, it is closed automatically. At most `thread_max_active` (3) at a time. Unit tests: `tests/test_threads.py`.

## Daily paper reading: the open problem list

The scout (`aftd/agents/scout.py`) is the Proposer's reading: it records the open problems in new papers into a
list. The list is separate from the DAG: the sentence at the end of a paper saying "we do not know whether ... holds" is not yet a Lean declaration, and formalizing it
faithfully is the job of step 2 above.

```bash
python3 -m aftd scout                      # one day's reading: fetch → screen → close reading → write the list
python3 -m aftd scout --dry-run            # only list new papers not yet read
python3 -m aftd scout --days 7 --max-papers 20
python3 -m aftd scout --arxiv 2610.01024 2609.17418   # skip fetching, read these papers directly

python3 -m aftd problems                   # list (--status open --topic fair_division -v)
python3 -m aftd problems show OP-4
python3 -m aftd problems papers            # which papers the scout read / screened out / skipped
python3 -m aftd problems set-status OP-4 dropped --note "trivial"
python3 -m aftd problems link OP-4 some_node --role partial
python3 -m aftd problems add --title ... --statement @q.txt --source arXiv:... --topic ...
python3 -m aftd problems export            # -> docs/open-problems.md (rewritten automatically after every scout)
```

**One reading has four steps.**

1. **Fetch.** arXiv's OAI-PMH (`oaipmh.arxiv.org`, the interface arXiv provides for bulk harvesting): by the groups containing
   `scout_categories` (default cs.GT, econ.TH, cs.DS, cs.CC, cs.DM) (cs, econ, math),
   take the records announced within the window, and only those whose identifier is not earlier than the window's starting month count as new papers (identifiers are assigned at announcement, so papers held up in
   moderation for several weeks still count, and revisions of old papers do not). **Conference papers** also go through arXiv: authors write "Full
   version of the EC 2026 paper" or "to appear in SODA 2027" in the comment, so `scout_venues` is "conference →
   comment phrase", matched together with the year in the comments of the same batch of records (DBLP has an anti-crawler challenge and OpenAlex's
   conference coverage is incomplete, so this is the only method that is reliable every day). When OAI-PMH fails it falls back to the arXiv search API (by submission-date
   window, searching `co:` for conferences), and failing that to the announcement list of rss.arxiv.org (rebuilt only at US Eastern midnight, before which it is the previous
   announcement). The window is "the last `scout_lookback_days` days", and papers already read are recorded in `scouted_papers` and not read again.
   Papers matching `scout_avoid` (a regex) are skipped outright. Full texts do not go through these interfaces; see step 3.
2. **Screen.** Abstracts go to the model in batches of 40, keeping only those with "formalizable mathematical content, **and** which left a question or
   have a result whose proof is not long and whose objects are formalizable", and assigning a topic (which must be in the curriculum).
3. **Close reading.** The full text goes into the corpus `papers/scout/` (the Proposer can later `paper_search` it too).
   First, mechanically extract the passages where "the paper itself says what is unsolved": preferably whole Open problems / Conclusion /
   Discussion / Future work sections, otherwise windows near cue words such as "conjecture", "remains open", "we do not know"; then the model writes them up as list entries.
   It also records the results the paper **has proved** that are worth formalizing (at most 3 per paper, main theorem first): the model reads the first
   few mechanically extracted theorem passages (headings like `### Theorem 1.2 .` and the start of the proof after them), and each needs an excerpt of the original (checked verbatim in the same way), the theorem number, a self-contained
   statement and a proof sketch. They go into the `paper_results` table (`PR-n`), not into the open
   problem list, and not onto the website's open problems page; the daily to-do (`logs/daily-<date>.md`) lists them in a separate section, and
   when formalizing they are attached via `aftd add`'s `paper_result: "PR-n"`, with the proof sketch automatically becoming the prover's `plan`.
4. **Export** `docs/open-problems.md`.

**Two kinds of entries, checked differently:**

| origin | What it is | Mechanical check |
|---|---|---|
| `stated` | Posed by the paper itself: numbered conjectures, explicitly stated open problems, the upper/lower bound gaps it points out | The `quote` must be an excerpt of the original, appearing **verbatim in the full text** ignoring case/punctuation/whitespace (≥6 words). A paraphrased quotation is rejected, and the model must either copy the original sentence or change it to `proposed` |
| `proposed` | **Posed by the scout itself** from the paper's content: cases the method looks like it generalizes to, the other half of a one-directional characterization, the next unhandled n | Must have a `rationale` (what the paper proved, what it did not touch, why this is open); at most 2 per paper |

Also: the topic must exist; entries with the same title, or the same source and position, are not collected twice; when a paper **claims to have solved** an entry already
on the list, it must attach an excerpt of the original, and the status becomes `reported_solved`: that is the paper's claim, not our check, and only
keeps the Proposer from spending effort on it.

**Status.** Only `open` / `reported_solved` / `dropped` are stored; the others are **derived** from the knowledge base: having a
linked node means `formalized`, and a linked theorem with role `statement` or `negation` being proved by Lean means
`settled_in_lean`. A `partial` (special case, small case, one direction) being proved counts only as progress. The list has no other kind of
"solved".

**Connection to the Proposer.** When the scheduler assigns the Proposer a topic, it puts the entries under that topic still `open`
(ranked by tractability × interest, at most `open_problems_in_prompt`) into the prompt. A theorem the Proposer
submits can carry `open_problem: "OP-4"` and `open_problem_role`: the node automatically carries
`meta.open_problem` (it is not rejected, only parked, with split budget 6), and the list entry is automatically linked and becomes `formalized`.
Pointing to a nonexistent entry, or one already dropped / reported_solved / settled, is rejected.

**Runs every day.** Called by `aftd daily`, and `aftd scout` can also be run on its own.

It uses the Proposer's model (can be specified separately with `"scout": {...}`). On Gemini Flash, close reading of one paper costs about $0.05–0.08,
and 10 papers a day plus screening is about $1. Unit tests: `tests/test_scout.py` (seconds, no Lean / API key / network needed).

## The interpreter: explaining Lean proofs in plain language

Lean makes results verifiable, but Lean proofs are written for Lean. `obtain ⟨c, e⟩ :=
Nat.Partrec.Code.fixed_point₂ hf` is a diagonal argument to those who know, and just a string of symbols to everyone else.
The round-trip check already says in natural language **what** each theorem asserts; the interpreter says **why it holds**:
first a paragraph of "proof idea", then step by step, with each step right next to the lines of Lean it corresponds to.

```bash
python3 -m aftd interpret --name self_halting_problem_undecidable   # look at one
python3 -m aftd interpret --domain tcs --write                      # a batch, written back to meta
python3 -m aftd interpret --topic automata --write --lang 简体中文  # another language
python3 -m aftd interpret --all --write --out export/proofs.md      # rewrite everything and export
```

After writing back, `aftd export` and `scripts/board.py` add a collapsible
"The proof, explained" block under each theorem.

The per-tactic trace reported by Lean during interpretation (the goals before and after each tactic) is also stored, in the database's
`traces` table (not in `nodes.meta`), and at snapshot time each theorem is written to `web/data/traces/<name>.json`.
The website's theorem page uses this as a proof stepper: click a tactic line, and beside it are shown the hypotheses and goal Lean had at that point,
and ←/→ step forward and back, like Lean's infoview, with no model needed. For theorems not yet interpreted,
use `aftd trace` to fill them in (runs only Lean).

**It is not a verifier.** The proof is verified by Lean; the explanation is only a reading aid, and every place it is shown says so.
Precisely because it is the only output in the whole system that is not machine-checked, three things are done to make errors as unlikely as possible and,
when they occur, detectable:

* **Grounded in what Lean actually sees.** By default the REPL is warmed up (about 90s) and the REPL's
  `allTactics` re-elaborates the proof, giving **the hypotheses and goal before every tactic executes**;
  every library lemma used in the proof is `#check`ed once, so the model reads the lemma's **real type** rather than
  guessing from its name. `--no-lean` skips this step and opens in seconds, but then the model can only imagine the intermediate states, and the output says so.
* **Mechanical checks, not model checks.** The explanation is structured (idea + several steps, each step citing a line range and the
  lemmas used), so it can be checked directly: the cited lines must exist, the steps must follow source order, **every tactic
  must be covered by some step**, and **every lemma mentioned must actually appear in the source** (a lemma not in the proof
  is a sign of a fabricated argument). This check lives in its terminating tool `submit_interpretation`, just as the Prover's `submit_proof` runs Lean: if it fails, the submission is rejected and the problems
  are returned as the tool result, the agent revises and resubmits, at most `interpreter_max_rounds` times; one that still fails is stored together with the list of problems and marked
  FLAG, and is never quietly let through. When Lean is attached it also has `lean_check`, so when the given goal states and lemma types are not
  enough it can look things up itself instead of guessing.
* **Bound to the source.** A stored explanation carries the hash of the Lean source; once a node is renamed or re-proved the explanation becomes invalid
  and is not shown as the explanation of the current proof.

Configuration (when `interpreter` is not given, the `verifier` model is used, so old configs need no change):

```json
{
  "interpreter": {"model": "claude-opus-5", "effort": "medium", "max_tokens": 16000},
  "interpreter_language": "English",
  "interpreter_max_rounds": 2,
  "interpreter_max_turns": 8
}
```

Only theorems are explained: a definition has no argument to tell, and its meaning is the passage read back by the round-trip check. Unit tests are in
`tests/test_interpreter.py` (seconds, no Lean / API key needed).

### Weekly report: what Lean accepted this week

Per-item explanations say how one proof goes; a reader who comes once a week wants another view, and has only about ten minutes:
which problems were solved this week, in which areas, from which papers, and what is still open. Another kind of reader arrives from a
link someone shared: with only two minutes, and no knowledge of any field's terminology. This is the interpreter's weekly report
(`aftd/agents/weekly.py`), laid out in layers so a reader can stop at any layer (`format: 3`):

* **One-minute version**: a summary paragraph + a scoreboard counted by verdict + 3–5 highlights, each with a verdict label and one sentence in
  **plain words** (`plain`) + numbers computed by code;
* **The week's story** (`lead`): pick one highlight (not a formalization) and tell it to a layperson in two to four paragraphs, with a small table when the material gives a concrete
  example (every number must be in the material);
* the title, summary, story, and every `plain` may contain **not a single abbreviation**, since these are the parts that get forwarded;
* **Overview table**: grouped by area, one row per result: title, verdict (Proved / Disproved / Partial /
  New result / Formalized), paper;
* **Cards by area**: one sentence per area on "what changed this week", and one card per result: one plain sentence,
  **Before / Now two columns** (what the situation was, what is now known; for a formalization it reads "What is checked",
  with credit going to the paper), why it matters, the idea; linking to arXiv and the Lean theorem, with helper theorems folded below;
* **Still-open problems** and a **glossary**. The full text (excluding the glossary) is at most 2800 words, and the page shows two reading times, for the short version and the full text.
* **Sharing**: the whole report, the story, and every result have a share button (on a phone it opens the system share sheet; on a computer it copies
  "one sentence + link"); each result's anchor is taken from the main theorem name (`#r-<main>`) and does not change on regeneration.
* **Chinese version** (`weekly_chinese`, on by default): after the English passes all checks, another call translates the short layers
  (title, summary, story, each result's title and plain sentence, still-open problems) into Chinese, on a separate page
  `weekly/<week>/zh/`, with each item linking back to the English card and the Lean. The translation also passes mechanical checks: every result is present in order,
  numbers may only be those that appear in the English (the table in the story is checked cell by cell), arXiv numbers, no personal names or "et al.", no
  "breakthrough / first", abbreviations only those defined in the English version, and word limits. A translation that does not pass is not accepted, and the English is published as usual.

```bash
python3 -m aftd interpret --week                     # the week containing yesterday (run on Monday = the week that just ended), print only
python3 -m aftd interpret --week 2026-W40 --write    # publish: one page weekly/2026-W40/ on the website + one News entry
python3 -m aftd interpret --week 2026-10-01 --out export/weekly.md --lang 简体中文
```

The same standard as per-item explanations: the material is collected by code, the model only writes, and what it writes is checked before it is kept:

* **Material**: theorems whose first `node_proved` falls in this week and whose axioms are all trusted, grouped by source paper, with the
  English statement, the proof idea the interpreter already has, the **provenance label** (original / erratum / literature /
  lemma, see `aftd/kb/provenance.py`), and citations; this week's News announcements; the statements proposed this week but not yet proved,
  and newly listed open problems.
* **Mechanical checks** (terminating tool `submit_weekly_report`; on failure it is sent back with all the reasons):
  - each field has a word limit, the full text is ≤ 2000 words, results ≤ 24, highlights 1–5;
  - a result comes from exactly one paper; each result's theorems must all have been accepted by Lean this week, and the main theorem cannot be a helper lemma;
  - **the verdict follows the provenance label**: if the main theorem is literature (a formalization), it can only be labeled Formalized and cannot be a highlight;
    erratum can only be labeled Disproved;
  - the body may not contain backticks, Markdown, or unsupported words like "major / breakthrough / the first …";
  - the full name of an author of a cited paper or "et al." may not appear;
  - **no fabrication**: arXiv numbers, citations such as "Theorem 4.1 / Section 5", fractions, decimals, and numbers of two or more digits
    (including spelled-out ones like "twenty-one") must all appear in the material (a "Thm 7" in the material counts as "Theorem 7");
  - abbreviations: common ones (EF1, EFX, MMS, PROP1, PJR+, OPT, etc., see `TERMS`) use the definitions written in code,
    overriding the model's; other abbreviations must be in the glossary, and their expansion must be the exact wording of the material; an expansion the model made up from the letters
    (including phrases in the body whose initial letters spell the abbreviation) is always sent back.
* **Review**: after the mechanical checks pass, another model call checks each card against the material for verdict label, direction, and numbers;
  any problem it raises must come with the **original sentence** from the material, a problem that cannot quote one is void, and one that can is sent back to the writer.
* At most `weekly_max_rounds` (5) rounds; one that still fails is marked FLAG and `--write` refuses to publish it; `weekly_review`
  can turn off the review.
* **The site also gates it**: the report is stored at `platform/web/weekly/<week>.json` (`format: 3`, the old 2 can also be read),
  and `build.py` generates one page per week (plus a `zh/` page when a Chinese version exists); the build fails if a named declaration is not a Lean-verified theorem,
  the verdict label is unrecognized, the format version is wrong, or the number of items in the Chinese version does not match the English.

The weekly report is a separate step after daily (`aftd daily --phase weekly`, which `scripts/daily.sh` runs after `explain`):
once the daily publish and explanations for Sunday are done, the report for that week (Monday to Sunday) is written, committed separately,
and the website updated separately; on the last day of a month the monthly report for that month is written likewise. Setting `weekly_report` / `monthly_report` to false
disables writing them. An existing one is not rewritten; a failing weekly report does not affect that day's publish. Unit tests are in `tests/test_weekly.py`.

### Research blog (`aftd/agents/blog.py`)

Each research-level result (as judged by `aftd/kb/research.py`: solving / refuting an open problem, answering a question posed here, an erratum,
or a partial result with a recorded `advance`) merits a short-paper-style article, placed under **Research Blogs** to the right of the site's Knowledgebase:
abstract, introduction (which paper the problem comes from, what is known), main result (the site pulls the main theorem's Lean statement
from the knowledge base), proof idea, discussion, references.

* **Stories**: research-level results first proved in the last `blog_days` (default 7) days, grouped by open-problem entry, otherwise by paper,
  otherwise by the theorem itself, one post per group; the material is collected by code (English statement, Lean statement, the research-level rationale, the interpreter's
  proof idea, the lemmas depended on, the original text of the entry, the paper title).
* **Drafting**: after the explain step each day, the interpreter's model drafts; `submit_post` does mechanical checks (every section non-empty and
  within the word limit, names in backticks must be in the material, arXiv numbers must be in the material, no author names or "et al.",
  no "breakthrough / first"), and then a second call reads it against the material, sending back any problem for which it can give a quotation from the source.
* **Review**: drafts are in `state/blog/<slug>.json` and are not on the website. CC reviews them each day after step 1
  (`scripts/daily_claude_blog.md`): edit the text in the JSON, and `aftd blog approve` re-checks and writes to
  `platform/web/blog/`, going live at the 20:00 publish; ones not worth it get `aftd blog drop --why`.
  With `claude_code: false`, drafts that pass the checks are approved directly.
* **Tweets**: whoever rates a result top writes its tweet (`--tweet`). AFTD does not post it: `aftd blog tweets` lists the ones waiting,
  each with a link that opens X with the text filled in.

```bash
python3 -m aftd blog list                # drafts awaiting review
python3 -m aftd blog show SLUG           # one post, as Markdown, with the file to edit
python3 -m aftd blog approve SLUG        # check again, put it in the website directory
python3 -m aftd blog drop SLUG --why "…"
python3 -m aftd blog tweets              # top results' tweets not yet posted, with links that open X
python3 -m aftd blog tweeted SLUG        # posted: take it off the list
python3 -m aftd blog draft --days 7      # draft manually (normally done by the explain step)
```
