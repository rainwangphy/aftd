"""Configuration for the AFTD auto-formalization system."""

from __future__ import annotations

import json
import os
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent

# Only these axioms may appear in `#print axioms` for a node to count as proved.
# `sorryAx` (sorry), `Lean.ofReduceBool` (native_decide) and anything the agent
# declares itself are therefore rejected automatically.
TRUSTED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


@dataclass
class ModelSpec:
    model: str = "claude-opus-5"
    effort: str = "high"  # low | medium | high | xhigh | max
    max_tokens: int = 32000
    thinking: bool = True


@dataclass
class Config:
    # --- paths ---
    root: Path = ROOT
    lean_dir: Path = ROOT / "lean"
    db_path: Path = ROOT / "state" / "kb.sqlite3"
    log_dir: Path = ROOT / "logs"
    # The literature corpus the Proposer reads before it formalizes anything.
    papers_dir: Path = ROOT / "papers"

    # --- models (per agent; all default to Opus 5) ---
    manager: ModelSpec = field(default_factory=lambda: ModelSpec(effort="high"))
    proposer: ModelSpec = field(default_factory=lambda: ModelSpec(effort="high"))
    prover: ModelSpec = field(
        default_factory=lambda: ModelSpec(effort="xhigh", max_tokens=48000)
    )
    # Back-translation and the faithfulness judgement. Two short structured calls
    # per candidate statement, so this can be a cheaper model than the others --
    # but not a *worse reader*, since it is the only thing standing between a
    # mis-formalized statement and a machine-checked proof of the wrong theorem.
    verifier: ModelSpec = field(
        default_factory=lambda: ModelSpec(effort="high", max_tokens=8000)
    )
    # Explains proved theorems in words (`aftd interpret`). Unset means the
    # verifier's model with room for a longer answer -- the same provider, so a
    # config written before the interpreter existed keeps working.
    interpreter: ModelSpec | None = None
    # The scout (`aftd scout`): the Proposer's daily reading of new papers for
    # open problems. Unset means the Proposer's model -- it is the Proposer's
    # reading, and the Proposer is who later draws on the list.
    scout: ModelSpec | None = None
    # Scores the Proposer's candidate questions (agents/referee.py). Unset means
    # the verifier's model. A different model family from the Proposer's is
    # better: a model is a lenient judge of what it would have proposed itself.
    referee: ModelSpec | None = None
    # Answers questions about long-term memory by code over it (agents/recall.py).
    # Unset means the verifier's model; its sub-calls (`recall_sub`) default to
    # the same model without thinking and with a short answer.
    recall: ModelSpec | None = None
    recall_sub: ModelSpec | None = None

    # Opt into server-side refusal fallbacks (harmless if the API rejects it:
    # the client retries once without the beta and remembers).
    refusal_fallback: bool = True

    # --- provider ---
    # "anthropic" (ANTHROPIC_API_KEY), "gemini" (GEMINI_API_KEY, else the key
    # file below) or "deepseek" (DEEPSEEK_API_KEY, else its key file). The agent
    # loop is provider-agnostic; only `llm.make_llm` branches. Set the per-agent
    # `model` names to match whichever you pick.
    provider: str = "anthropic"
    gemini_key_file: str = "api_keys/gemini_api.txt"
    deepseek_key_file: str = "api_keys/deepseek_api.txt"
    # One Gemini/DeepSeek HTTP call's timeout, in seconds; a timed-out call is
    # retried (up to 5 tries). At 1800 one stuck call held the formalize lane
    # for 3 hours (2026-10-20); a 40k-token answer takes under 10 minutes.
    llm_timeout_s: float = 900.0

    # --- Lean ---
    # Everything the REPL imports once at startup. Narrowing this list makes
    # startup much faster at the cost of hiding parts of Mathlib from the agents.
    prelude_imports: list[str] = field(default_factory=lambda: ["Mathlib"])
    # Recycle an idle REPL grown this much past its size after its first sync
    # (0 = never), or older than repl_max_age_h. A restart replays the log
    # committed since the compiled KB: minutes, so not too often.
    repl_max_growth_gb: float = 8
    # Each imported .olean is a memory map, and a process past the kernel's
    # vm.max_map_count cannot even start a thread ("failed to create thread").
    # Mathlib and core take ~52.6k maps (five files a module); a knowledge-base
    # module takes one. The compiled preload imports no more modules than fit
    # in vm.max_map_count - repl_base_maps - repl_map_margin, and replays the
    # rest; raising vm.max_map_count lifts the cap by itself.
    repl_base_maps: int = 52600
    repl_map_margin: int = 500
    # Preload bundles (aftd/lean/bundles.py): the proved nodes compiled, in
    # replay order, into a chain of modules of up to `repl_bundle_size` nodes
    # each, which a REPL imports in a few maps and seconds. Only nodes first
    # proved `repl_bundle_min_age_h` ago (later edits come within hours), and
    # only once `repl_bundle_min_batch` of them wait; the scheduler lane builds
    # at most `repl_bundle_max_per_run` bundles an hour, on
    # `repl_bundle_threads` threads. The dir ("" = lean/.lake/aftd-bundles)
    # is outside lake's build, so building takes no build lock. True for every
    # REPL, or the lanes whose REPLs use them (["formalize"]); either builds.
    repl_bundles: bool | list = False
    repl_bundle_dir: str = ""
    repl_bundle_size: int = 250
    repl_bundle_min_age_h: float = 6
    repl_bundle_min_batch: int = 50
    repl_bundle_max_per_run: int = 4
    repl_bundle_threads: int = 2
    repl_bundle_timeout: int = 3600
    repl_max_age_h: float = 6
    repl_startup_timeout: int = 1200  # `import Mathlib` takes ~90s cold
    check_timeout: int = 180  # one candidate proof elaboration
    # Replaying a proved node into the env. A node Lean already accepted is
    # not judged again here: one that does not fit restarts the session into
    # the same node, for ever (2026-12-09: 60 KB `decide` certificates took
    # 450 s each alone at load 200, and every REPL looped on them for hours).
    commit_timeout: int = 1800
    lake_build_timeout: int = 7200  # full offline `lake build` re-verification
    # Build each newly proved node's module with `lake build` before it counts.
    # The REPL can accept what the offline build rejects -- a `match` the
    # session deduplicates against an earlier one, an import the DAG never
    # recorded -- and "proved" has to mean the module builds.
    offline_gate: bool = True
    offline_gate_timeout: int = 1200
    # One accept of a node at a time, across processes: how long a second one
    # waits for the first (whose batch may build for minutes) before it gives up.
    accept_lock_wait_s: float = 120.0
    max_heartbeats: int = 1000000  # Lean default is 200000; 0 = unlimited
    # --- `aftd import`: Lean proofs written elsewhere, compiled here ---
    # The compute an import may cost. Over budget is refused before Lean runs:
    # more non-blank lines than this, or a `set_option maxHeartbeats` above
    # this (0 = unlimited is always refused). The elaboration gets
    # `import_check_timeout` seconds; the offline build `offline_gate_timeout`.
    import_max_lines: int = 2000
    import_max_heartbeats: int = 4000000
    import_check_timeout: int = 600
    max_rec_depth: int = 4000
    # Applied at REPL startup. Must match `lean/lakefile.toml` [leanOptions], or
    # the REPL could accept a proof that the offline `lake build` rejects.
    lean_options: dict = field(
        default_factory=lambda: {
            "autoImplicit": "false",
            "relaxedAutoImplicit": "false",
            "maxSynthPendingDepth": "3",
        }
    )

    # --- round-trip verification (both directions must agree) ---
    # Off means statements are inserted on Lean elaboration alone, which catches
    # nothing about whether the Lean says what the English says.
    roundtrip: bool = True
    # Also re-formalize the English blind and compare the two Lean statements.
    # The backward pass asks "does the Lean say what the caption says"; this asks
    # "does the caption determine the Lean", which is what catches a caption
    # written loosely enough to fit any formalization. Costs two more calls per
    # statement per round.
    roundtrip_forward: bool = True
    # Before asking a model to compare the two signatures, let Lean try to derive
    # each from the other. When a tactic settles it the answer is machine-checked
    # and the model is not consulted at all.
    roundtrip_lean_probe: bool = True
    # A probe is cut short by Lean's own heartbeats, which fail the command and
    # leave the REPL running. Up to six run per statement, and a tactic that
    # needs more is not the quick machine-checked verdict the probe is for.
    roundtrip_probe_heartbeats: int = 60000
    # Wall-clock backstop for a probe. Passing it kills the REPL, and the next
    # command pays the import and the replay again (minutes at load 200): at
    # 30 s one `aftd add` of 14 entries ran 4 h 43 min (2026-12-29).
    roundtrip_probe_timeout: int = 180
    # Minutes of Lean checking one entry of `aftd add` may use (0 = no limit);
    # later checks of that entry fail at once and the next entry starts.
    add_entry_minutes: int = 60
    # How many times one declaration may fail the check and be resubmitted within
    # a single proposer call before it is dropped.
    roundtrip_max_rounds: int = 3
    # Let the Proposer pull a paper it has not got locally (arXiv, read-only).
    papers_fetch: bool = True

    # --- interpreter (proofs explained in words; not a verification step) ---
    # The language explanations are written in, as a name the model understands
    # ("English", "Chinese", "简体中文"). `aftd interpret --lang` overrides it.
    interpreter_language: str = "English"
    # The daily explain step: how many theorems are explained at once, each
    # worker with its own REPL. They start from the compiled knowledge base
    # (`import AFTD`) when `lake build AFTD` passes within the timeout, rather
    # than replaying every proved node; otherwise (or when the root would pass
    # vm.max_map_count) `explain_replay_workers` replay on preload bundles.
    explain_workers: int = 3
    # Workers when the root cannot be built and each replays the knowledge
    # base on preload bundles instead (a REPL each, ~7-12 GB; recycled past +8 GB).
    explain_replay_workers: int = 3
    explain_build_timeout: int = 1200
    # The explain step stops taking theorems after this many hours; the rest
    # wait for the next day's step. `scripts/daily.sh` kills the step outright
    # two hours past it: on 23 November one hung for two days.
    explain_hours: float = 8.0
    # Earlier days' theorems still unexplained (an explain step stopped
    # midway) are taken up again for this many days.
    explain_backlog_days: int = 7
    # How many times an explanation that fails the mechanical grounding check
    # (a cited line that does not exist, a tactic no step covers, a lemma the
    # proof never mentions) is sent back before it is kept with its failures.
    interpreter_max_rounds: int = 2
    # Tool-calling turns per theorem: the submissions above plus a few
    # `lean_check` look-ups when the goal states leave something unclear.
    interpreter_max_turns: int = 8
    # Whether `aftd daily --phase weekly` publishes the week's report on a
    # Sunday, after that day's daily (`aftd interpret --week`).
    weekly_report: bool = True
    # Whether it publishes the month's report on the month's last day
    # (`aftd interpret --month`).
    monthly_report: bool = True
    # How many times a weekly report that fails its mechanical checks (word
    # limits, undefined abbreviations, a name Lean did not accept...) is sent
    # back before it is kept, flagged and unpublished.
    weekly_max_rounds: int = 5
    # After the mechanical checks pass, a second model call reads every card
    # against the material (outcome, direction, numbers); the problems it can
    # back with an exact quote go back to the writer like any refusal.
    weekly_review: bool = True
    # The day's News entry opens with a few sentences on what moved
    # (agents/digest.py), written from the day's record and checked as a
    # weekly card is; on a day with a research-level result its reasons lead.
    daily_digest: bool = True
    # The research blog (`aftd blog`): every research-level result gets a
    # post written like a short paper, drafted by the interpreter's model
    # after the day's explanations, checked as a weekly report is, and
    # published once Claude Code approves it (on the checks alone without it).
    research_blog: bool = True
    blog_days: int = 7  # results proved this many days back still get a post
    blog_max_rounds: int = 4
    blog_chinese: bool = True  # each approved post also in Chinese, checked against it
    # Then a Chinese version of the short layers (title, summary, the story,
    # every result's headline and plain line, what is still open), translated
    # from the checked English and checked for the same numbers; the site
    # gives it its own page. One that fails is left out, never the report.
    weekly_chinese: bool = True

    # --- scout: daily reading for open problems (see agents/scout.py) ---
    # arXiv categories read every day.
    scout_categories: list[str] = field(
        default_factory=lambda: ["cs.GT", "econ.TH", "cs.DS", "cs.CC", "cs.DM"]
    )
    # Proceedings, found through the arXiv comment field ("appeared in SODA
    # 2026"): venue -> phrases, each searched together with the year.
    scout_venues: dict[str, list[str]] = field(
        default_factory=lambda: {
            "EC": ["EC", "Economics and Computation"],
            "SODA": ["SODA"],
            "STOC": ["STOC"],
            "FOCS": ["FOCS"],
            "ICALP": ["ICALP"],
            "ITCS": ["ITCS"],
            "SAGT": ["SAGT"],
            "WINE": ["WINE"],
            "AAMAS": ["AAMAS"],
            "IJCAI": ["IJCAI"],
            "AAAI": ["AAAI"],
        }
    )
    # arXiv lists a paper a day or so after submission, so each reading looks
    # back this many days and skips what it has already read.
    scout_lookback_days: int = 3
    scout_harvest_limit: int = 600  # per feed
    scout_screen_batch: int = 40  # abstracts per screening call
    scout_max_papers: int = 10  # full readings per run
    scout_max_turns: int = 24  # per paper: its open problems, and the results it proves
    scout_passage_chars: int = 14000  # open-problem passages shown up front
    # The Referee scores the problems the scout raises itself (not the ones a
    # paper states); one it vetoes or scores below question_min_score is dropped.
    scout_referee: bool = True
    # Regexes (case-insensitive) over title, abstract and comment: papers to skip.
    scout_avoid: list[str] = field(default_factory=list)
    # Where the list is exported after every reading. Empty string: not at all.
    open_problems_md: Path | None = ROOT / "docs" / "open-problems.md"
    # How many open entries of its topic the Proposer is shown per call.
    open_problems_in_prompt: int = 6
    # How many recent paper results of its topic the Proposer is shown per call.
    paper_results_in_prompt: int = 8

    # --- computing (aftd/sandbox.py): Python with SymPy, NetworkX, SAT/SMT, PARI,
    # nauty, and optionally SageMath, run under bubblewrap. Empty: agents have
    # only Lean's `#eval`.
    compute_python: str = ""  # the interpreter of the separate compute environment
    compute_timeout: float = 120.0  # wall-clock seconds per run
    compute_mem_mb: int = 8192
    compute_threads: int = 4
    # Long computations (kb/jobs.py): `aftd compute --long HOURS` queues one;
    # the scheduler starts at most `long_compute_parallel` at once, each with
    # `long_compute_threads` threads and `long_compute_mem_mb`, for at most
    # `long_compute_max_hours`. 0 parallel: off.
    long_compute_parallel: int = 0
    long_compute_threads: int = 8
    long_compute_mem_mb: int = 32768
    long_compute_max_hours: float = 24.0
    # SageMath, in an environment of its own (it pins its own versions of
    # everything): the interpreter of that environment. Empty: no Sage. A run
    # asks for it (`engine: "sage"`, `aftd compute --sage`) and gets this
    # wall clock instead, since `from sage.all import *` alone takes seconds.
    compute_sage_python: str = ""
    compute_sage_timeout: float = 180.0
    # Runs per agent call: computing is for when the answer changes what the
    # agent does next, and every run costs turns the proof needs.
    compute_max_runs_prover: int = 4
    compute_max_runs_proposer: int = 12

    # --- the daily run (`aftd daily`, see daily.py) ---
    daily_formalize: int = 4  # list entries the Proposer formalizes per day
    daily_formalize_min_tractability: int = 3  # skip entries rated harder than this
    formalize_workers: int = 1  # items the formalize lane states at once
    # The stating queue's order (daily.formalize, the user 2026-10-26): the
    # questions adopted from the proposing lane first, then a list entry for
    # every `formalize_results_per_entry` paper results. A paper result waits
    # at most `formalize_result_days`; older, it stays listed but out of the queue.
    formalize_results_per_entry: int = 2
    formalize_result_days: float = 14.0
    # Claude Code works its inbox (aftd/kb/inbox.py, scripts/inbox_cc.sh) in
    # these hours, local time ("always" for all day), in sessions of at most
    # `cc_session_minutes`, up to `cc_parallel` at once; an urgent item (a
    # blog post to review) starts a session at any hour.
    cc_hours: str = "11:30-19:30"
    cc_session_minutes: int = 180
    cc_start_backlog: int = 3  # items waiting before a session starts (an urgent one: at once)
    cc_parallel: int = 2  # sessions at most at once; each takes items one by one
    cc_parallel_backlog: int = 10  # items waiting per running session before another starts
    # Memory one session and everything it starts may hold, together (a cgroup;
    # 0 = no cap). Past it the kernel kills the largest process, a Lean run, not
    # the session: on 6 November one Codex scratch `lean` reached 204 GB.
    cc_session_memory_gb: int = 64
    # Who runs a session: "claude" (Claude Code) or "codex" (Codex CLI); slot k
    # runs `cc_agents[(k-1) % len]`, so ["claude", "codex"] with two slots has
    # one of each. An agent at its usage limit or not installed leaves its slots idle.
    cc_agents: list = field(default_factory=lambda: ["claude"])
    # Codex does the frontier work and Claude Code only the checks that matter
    # most (the user, 2026-12-17: "frontier agent全都用codex，cc只负责做最重要的
    # 检查"): a result Codex would rate `top` is published only once Claude Code
    # agrees (kb/inbox.py `takes`, cli.py `_top_check`); besides, what Codex may
    # not take: a failed publish, a question to review.
    claude_checks_only: bool = False
    # Claude Code stands in for Codex (the user, 2026-12-25, both Codex accounts
    # out of quota): it takes the deep items too, by Codex's rules, whatever
    # `claude_checks_only` says. To switch: this, `cc_agents`, `cc_parallel` and
    # `cc_session_minutes`.
    claude_deep: bool = False
    # The model and effort of its inbox sessions; "": scripts/claude_model.sh
    # chooses, and the CLI's own setting.
    claude_model: str = ""
    claude_effort: str = ""
    # What the day's release waits for does not wait for Codex (the user,
    # 2026-12-17: "不能影响每天的更新"): with Codex at its usage limit, or a post
    # unreviewed for this many hours whatever the reason, Claude Code reviews it.
    claude_review_after_hours: float = 2.0
    # Codex accounts: CODEX_HOME folders, each logged in on its own; a session
    # runs on the first not at its usage limit (scripts/codex_account.sh).
    # []: ~/.codex alone.
    codex_homes: list = field(default_factory=list)
    codex_model: str = ""  # Codex's model and reasoning effort; "": its own config.toml
    # The model for a Codex session whose first item is a proof the agents are
    # stuck on (kb/inbox.py `stuck_proof`); "": `codex_model` for every session.
    codex_stuck_model: str = ""
    # The model for choosing campaigns (scripts/campaign_pick.sh) and for a
    # Codex session whose first item is a campaign's (the user, 2026-11-28:
    # "让codex自己选题 自己campaign … 用astra"); "": `codex_model`.
    codex_campaign_model: str = ""
    # Codex gives up a proof the agents are stuck on instead of working it (the
    # user, 2026-11-01: "卡住的证明就放弃就行了"): a stuck deep item is returned
    # unworked, a stuck `prove` item left for Claude Code, and a campaign past
    # `codex_deep_sessions` is not filled again. Overrides `codex_stuck_model`.
    codex_give_up_stuck: bool = False
    # With no campaign still worked (all settled or given up), the scheduler
    # runs scripts/campaign_pick.sh once per `campaign_pick_days`: post-mortems
    # of the ones given up, then a Codex session ranking the next candidates
    # in state/campaigns/candidates-<day>.md, for the operator to choose from.
    campaign_autopick: bool = False
    campaign_pick_days: float = 7.0
    # The picks start by themselves (the user, 2026-11-18: "自动启动 不要停"):
    # the pick session states its ranked goals and lists them in
    # state/campaigns/picks-<day>.json, and while fewer than `campaign_slots`
    # campaigns are worked the best one not tried yet joins `codex_campaign`
    # (kb/campaign.py `adopt`); a pick runs again once none is left.
    campaign_autostart: bool = False
    campaign_slots: int = 2
    # At most `campaign_long_slots` of the slots go to campaigns that have run
    # `campaign_long_sessions` sessions (0: no such limit); these take turns,
    # and the others go to new goals (kb/campaign.py `paused`). On 2026-12-17
    # three campaigns of 9 sessions each had held all three slots for two days.
    campaign_long_sessions: int = 5
    campaign_long_slots: int = 1
    # Breadth before depth (kb/screen.py; the user, 2026-11-18): each open
    # problem of interest >= `screen_min_interest` gets one cheap session
    # that computes its smallest open cases (`screen_turns` turns,
    # `screen_compute_runs` runs of `screen_timeout` s on `screen_threads`
    # threads); the scheduler screens `screen_per_hour` an hour in
    # `screen_workers` processes (0: off). A report scoring >= `screen_promote`
    # on a central question earns `screen_sprint_sessions` frontier sessions
    # ahead of the campaigns (0: no sprints).
    screen_per_hour: int = 0
    screen_workers: int = 4
    screen_min_interest: int = 5
    screen_turns: int = 24
    screen_compute_runs: int = 8
    screen_timeout: float = 600.0
    screen_threads: int = 8
    screen_promote: int = 7
    screen_sprint_sessions: int = 2
    # A campaign runs while its bottleneck moves (the user, 2026-11-04, after
    # seven campaigns with no top result). Since 2026-11-27 Lean says whether
    # it moved (kb/campaign.py `lean_mark`): a statement on the blueprint's
    # `Lean:` bottleneck line, open as the session began, proved before the
    # next one; sessions taken earlier are read from their notes ("Bottleneck:
    # moved" or "unchanged"). Past `codex_deep_sessions`, it ends
    # once its last `campaign_stall_sessions` notes all say unchanged (or say
    # nothing), or at `campaign_max_sessions`; with `campaign_harvest`, one
    # last session first finishes and reports its partial results.
    # The improver (aftd/improve.py, scripts/improve.sh; RSI loop L3): once a
    # week on `improve_weekday` (0 Monday) a Codex session proposes one
    # bounded edit (at most `improve_max_lines` lines) of the prover's base
    # prompt; it is benched on `improve_suite`'s dev split against the current
    # policy with `improve_workers` REPLs, and promoted only with a paired net
    # gain of `improve_min_gain` items that holds on the test split.
    improve_weekly: bool = False
    improve_weekday: int = 2
    improve_suite: str = "prover-v1"
    improve_workers: int = 4
    improve_min_gain: int = 3
    improve_max_lines: int = 40
    # Research compounding (kb/followup.py; the user, 2026-12-02, on RSI): a
    # top result, and the newest medium one no older than
    # `followup_medium_days`, gets a Codex session that writes its method as
    # a technique note and states the follow-up questions it opens, which
    # the campaigns start from; `followup_per_day` sessions a day (0: off),
    # each result tried `followup_tries` times at most.
    followup_per_day: int = 0
    followup_medium_days: float = 7.0
    followup_tries: int = 2
    campaign_stall_sessions: int = 2
    campaign_max_sessions: int = 15
    campaign_harvest: bool = True
    codex_hours: str = "always"  # Codex's hours, as `cc_hours` for Claude Code: its own quota
    codex_session_minutes: int = 300  # as `cc_session_minutes`: a deep item takes hours
    # Codex's deep queue (inbox kind `deep`, Codex's alone, before its other
    # items): the main statements of open problems parked out of the agents'
    # reach, each worked up to `codex_deep_minutes` in a session. At most
    # `codex_deep_open` wait at once; a statement gets `codex_deep_sessions`
    # sessions at most, `codex_deep_retry_days` apart.
    codex_deep_open: int = 2
    # With this many deep items at work, Codex's next session takes the other
    # items first (stating, proving, threads), or they would never have a turn
    # behind a deep queue that is always topped up. 0: deep items always first.
    codex_deep_parallel: int = 0
    codex_deep_minutes: int = 180
    codex_deep_sessions: int = 3
    codex_deep_retry_days: float = 3.0
    # Long campaigns (the user, 2026-10-26: "we need a top-tier result"): the
    # statements named here always have a deep item waiting, first among the
    # deep ones and outside the limits above, until one is settled.
    codex_campaign: list[str] = field(default_factory=list)
    # Campaigns the user wants worked until settled (2026-12-23): neither the
    # stall rule, nor `campaign_max_sessions`, nor taking turns applies, and
    # their items are urgent.
    campaign_keep: list[str] = field(default_factory=list)
    codex_effort: str = ""
    # The speed of Codex's inbox sessions (`service_tier`): "fast" is twice as
    # fast and uses more of the quota (the user, 2026-12-26: use a week's quota
    # up before it is reset). Empty: the CLI's own choice.
    codex_service_tier: str = ""
    # What the agents gave up on (a parked open problem, an entry no statement
    # survived for), Claude Code too when it was handed up, goes back to the
    # agents every `retry_days`, `retry_per_day` a day, most valuable first.
    # The site's status page: the scheduler lane pushes what the lanes are
    # doing every `status_minutes` (scripts/status_push.sh); 0 for never.
    status_minutes: int = 10
    # The consistency checks (aftd/checks.py), hourly from a quarter past:
    # logs/checks-<day>.md lists what ran and left nothing behind.
    checks_hourly: bool = True
    retry_days: int = 14
    retry_per_day: int = 3
    # The daemon (aftd/daemon.py): the agents proving all day.
    daemon_cost_usd: float = 20.0  # spending cap per day (up to the publish)
    daemon_cores: int = 16  # the least busy cores it runs on, Lean included
    daemon_publish: str = "20:00"  # local time of the day's publish
    daemon_idle_minutes: float = 10.0  # sleep when there is nothing to prove
    deepseek_lane: bool = True  # a second lane on DeepSeek, off-peak only
    deepseek_model: str = "deepseek-flash"
    # Set by the DeepSeek lane (daemon.py): a call that falls in peak hours --
    # a proof begun off-peak that runs on into a peak -- waits for off-peak.
    deepseek_off_peak_only: bool = False
    deepseek_cost_usd: float = 10.0  # its cap per day, at the prices it pays
    deepseek_peak_margin_minutes: float = 20.0  # take nothing new this close to peak
    formalize_lane: bool = True  # a lane that only formalizes list entries, beside the proving
    # A lane that raises new questions (daemon.py `propose`): up to
    # `propose_sessions` sessions a day of `propose_agent` (scripts/propose.sh,
    # its rules in scripts/codex_propose.md), `propose_gap_minutes` apart, each
    # at most `propose_session_minutes`. They pitch through `aftd candidates
    # pitch` (aftd/pitch.py): the Referee scores at most `propose_max_pitches`
    # a day, and at most `propose_max_candidates` pass to Claude Code's review.
    proposing_lane: bool = False
    propose_agent: str = "codex"
    propose_sessions: int = 3
    # Spread over the day (the user, 2026-10-27): at 120 minutes the three
    # sessions all ran between 20:20 and 01:40, and nothing new came for the
    # next eighteen hours.
    propose_gap_minutes: int = 480
    propose_session_minutes: int = 90
    # With `propose_agent` "claude" (scripts/propose_claude.sh): each session takes
    # the next `propose_areas_per_session` of these topics in turn and asks at
    # most one question in each.
    propose_areas: list = field(default_factory=lambda: [
        "graphs", "fair_division", "statistical_mechanics", "combinatorics",
        "online_algorithms", "quantum", "social_choice", "approximation",
        "learning", "information"])
    propose_areas_per_session: int = 3
    propose_max_pitches: int = 30
    propose_max_candidates: int = 10
    # Whether Claude Code reviews what the Referee passes. Off (the user,
    # 2026-10-26: "如果referee认为可以接那就接"): the Referee's pass adopts it.
    propose_review: bool = False
    # A passed question at or above this score (the same 1..5 scale as
    # question_min_score) is formalized ahead of the list; one between the two
    # goes on the open-problem list as a plain entry (the user, 2026-10-28: all
    # 20 of Codex's first questions passed, at 3.1 to 3.7, so the floor alone
    # did not rank them).
    question_priority_score: float = 3.5
    # A lane that only keeps the clock (daemon.py `schedule`): the day's inbox
    # items, the scout's readings at `read_at`, Claude Code's sessions hourly,
    # the publication. Off, the gemini lane publishes and cron does the rest.
    scheduler_lane: bool = True
    # Two readings. OAI-PMH usually has the day's papers by 10:30 (a second at
    # 12:30 read none new on 22 and 23 October), but not always: on 30 October
    # the newest ~200 (2610.39xxx-40xxx) reached it after 10:30. The second
    # reads only what the first could not see.
    read_at: list = field(default_factory=lambda: ["10:30", "13:30"])
    # The environment of the jobs the scheduler starts (AFTD_CLAUDE,
    # CLAUDE_CONFIG_DIR, ...): what cron used to set for them.
    cc_env: dict = field(default_factory=dict)
    # Claude Code in the loop: it works the inbox of what the agents hand up
    # (kb/inbox.py). Off, the agents do all of it: nothing is handed up,
    # questions adopted on the Referee's say.
    claude_code: bool = True
    formalize_cost_usd: float = 15.0  # its cap per day
    daily_kb_proposals: int = 1  # Proposer batches drawn from the knowledge base
    daily_kb_proposals_no_papers: int = 3  # the same on a day no paper was read (arXiv announces nothing on weekends)
    # Those batches go to the topic with the most research material (open
    # problems, recent paper results), not the thinnest curriculum topic.
    daily_pose_from_frontier: bool = True
    # Research threads (kb/threads.py): hard questions kept up across days.
    thread_max_active: int = 3  # threads open at once
    thread_per_day: int = 2  # threads a day's run works on
    thread_stall_sessions: int = 3  # sessions without a proof before a thread pauses
    daily_hours: float = 3.0  # wall-clock cap for the whole run, 0 = none
    daily_cost_usd: float = 5.0  # spending cap for the whole run, 0 = none
    # Reading and formalizing stop starting new work past this share of the
    # time and cost caps, so the rest is left for proofs and explanations.
    daily_formalize_share: float = 0.4
    # Machine-wide coordination with other sessions sharing this checkout, by
    # the `mkdir` convention: a commit takes the git lock. Empty: no locking.
    git_lock_dir: str = ""

    # --- agent loop limits (the anti-chaos budget) ---
    prover_max_turns: int = 60  # tool-calling turns inside one prove attempt
    prover_max_attempts: int = 3  # attempts before the node is handed back
    # The proposer's loop is: survey Mathlib and the knowledge base, read the
    # sources, type-check every candidate, submit, then work through whatever the
    # round-trip check sends back. That last phase is not optional and it is what
    # a budget sized for "survey then submit" leaves no room for -- a proposer
    # that runs out mid-exchange discards everything it worked out.
    proposer_max_turns: int = 55
    manager_max_turns: int = 40
    max_depth: int = 4  # decomposition depth cap
    max_lemmas_per_split: int = 8

    # --- scheduler ---
    # Which curriculum domains this run works on. Empty list means "all of them".
    # Defaults to TCS alone: spreading a run across every domain dilutes it, so
    # opting in is deliberate (`--domain optimization,tcs`, or edit this list).
    active_domains: list[str] = field(default_factory=lambda: ["tcs"])
    workers: int = 1  # parallel agent turns
    frontier_target: int = 12  # keep at least this many provable open nodes
    propose_batch: int = 4  # statements requested per proposer call
    max_iterations: int = 0  # 0 = run forever
    max_cost_usd: float = 0.0  # 0 = no cap
    time_budget_s: float = 0.0  # 0 = no cap
    triage_every: int = 6  # manager triage cadence, in iterations
    direct_every: int = 20  # manager direction cadence
    triage_batch: int = 12
    max_decompositions: int = 2  # per node, before it is retired

    # --- long-term memory (see kb/memory.py) ---
    # Refuse, at the single write path and before any model call, a statement
    # memory has a verdict on -- whatever it is called now. Off: everything is
    # still recorded, nothing is refused.
    memory_gate: bool = True
    # Also fingerprint a theorem's elaborated type (one REPL call), which sees
    # through notation the text-level fingerprint does not (`a ∣ b` vs
    # `Dvd.dvd a b`).
    memory_elab_fingerprint: bool = True
    # An out-of-reach statement may come back once this many days have passed
    # *and* the proved part of the knowledge base has grown by this share --
    # or earlier, as soon as a related result is proved.
    memory_cooldown_days: float = 30.0
    memory_growth: float = 0.2
    # Each round of this many retries that also failed doubles the cooldown.
    memory_max_retries: int = 2
    # Failed statements of its topic shown to the Proposer per call.
    memory_in_prompt: int = 8

    # --- recall: reading memory by code, not by pasting it (agents/recall.py) ---
    # On: Prover, Proposer and Manager get the `memory_ask` tool. In
    # `scripts/eval_recall.py` (2026-10-07) it found 28 of 29 targets against
    # 18 for word matching, at $0.03-0.14 and one to four minutes a question.
    # The deterministic texts above are what every prompt still shows.
    memory_recall: bool = True
    memory_ask_per_run: int = 3  # memory_ask questions per agent run, 0 = no cap
    # The agents seldom ask on their own (10 `memory_ask` calls against 146
    # `memory_search` in the daily's tool log up to 10-16), so the daily's
    # prove step asks for them:
    # before the Prover retries a statement it failed on, the Recaller is asked
    # what memory holds about it and about related statements, in the
    # background while today's statements are being proved, and the answer
    # goes into that statement's prover context. Statements per prove step,
    # and how many questions run at once; 0 = off.
    memory_recall_prefetch: int = 6
    memory_recall_prefetch_workers: int = 3
    memory_recall_max_turns: int = 20  # Recaller tool-calling turns per question
    memory_recall_subcalls: int = 24  # llm_query calls per question
    memory_recall_sub_chars: int = 200_000  # one sub-call's prompt
    memory_recall_rows: int = 200  # rows one sql() call returns
    memory_recall_output_chars: int = 8000  # REPL output shown per cell
    memory_recall_cell_seconds: float = 30.0  # one cell's own time, sub-calls excluded
    memory_recall_answer_chars: int = 6000

    # --- the triviality probe (an `original`/`literature` theorem only) ---
    # Before a new research statement goes in, a fixed automation combinator
    # and `exact?` get one bounded try at it. One they close outright is not a
    # research question: an `original` one is refused as trivial, either kind
    # is refused as a duplicate when `exact?` finds the existing lemma, and a
    # trivial `literature` transcription goes in already proved.
    trivial_probe: bool = True
    # Bounded in heartbeats rather than seconds: a wall-clock timeout restarts
    # the REPL (minutes of `import Mathlib`), a heartbeat limit just fails.
    trivial_probe_heartbeats: int = 40000
    # Every other new theorem (a lemma of a decomposition, a partial result of
    # an open problem) is tried, once, against the most similar proved
    # theorems of the knowledge base -- `exact`, `simpa using`, with its own
    # definitions unfolded (kb/knowledge_base.py `_reuse_probe`): one that an
    # existing result closes goes in proved, by that result, instead of being
    # proved again (11-02: near-copies such as `hash_unit_first_truncated_probe_
    # cost_maximum`, "exactly unit_first_fixed_offset_mean_probe_maximum").
    # Before a statement goes up to the frontier agents, the verifier's model
    # says whether it is worth a session (agents/handup_triage.py): an open
    # problem's crux is parked instead (65 of the 161 returned in the week to
    # 2 November were the open problem itself); a question its source poses
    # as open, or one suspected false, goes up flagged.
    handup_triage: bool = True
    reuse_probe: bool = True
    reuse_probe_candidates: int = 6
    reuse_probe_heartbeats: int = 20000
    # Every `reuse_sweep_hours` the scheduler runs scripts/reuse_sweep.sh: the
    # theorems proved since are tried on the similar statements still to
    # prove (`aftd reuse`). 0: off.
    reuse_sweep_hours: float = 0.0
    # Ask Lean how an `original` theorem relates to the baseline it names
    # (kb/questions.py): one or two bounded implication probes per statement.
    question_axis_probe: bool = True
    # A Proposer call in a topic that has met its coverage target is not done
    # until it has added an original question (baseline + axis + delta).
    require_original_when_covered: bool = True

    # --- choosing questions by score (agents/referee.py) ---
    # The Proposer submits several candidate original questions; the Referee
    # scores them blind, side by side, and only the best go on to the round
    # trip and into the knowledge base. Off: every candidate that passes the
    # gates goes in, as before.
    question_scoring: bool = True
    question_candidates: int = 4  # original candidates asked for per call
    question_keep: int = 2  # at most this many kept per call
    # On the 1..5 scale of the weighted geometric mean: 3 is "a natural
    # variation people in the topic would note, with a plausible route".
    question_min_score: float = 2.8
    # A pitched question whose mean blind vote on naturalness or reach
    # (blind_gate.py, 1..5, from the statement alone) is below this is dropped
    # before the Referee. 0: no blind gate.
    question_blind_floor: float = 0.0
    question_blind_votes: int = 2  # votes per judging model
    # The local index of what papers already ask (asked_index.py), looked up by
    # the posing sessions of scripts/propose_claude.sh. "": none.
    asked_index: str = ""
    # Referee calls per Proposer call: the first batch plus revisions.
    question_score_rounds: int = 3
    question_weights: dict = field(
        default_factory=lambda: {"significance": 0.35, "novelty": 0.25, "depth": 0.2,
                                 "tractability": 0.2}
    )

    # --- context bounds fed to the prover ---
    max_dep_signatures: int = 40
    max_retrieved_nodes: int = 25

    @classmethod
    def load(cls, path: str | os.PathLike | None = None) -> "Config":
        cfg = cls()
        p = Path(path) if path else ROOT / "aftd.config.json"
        if p.exists():
            raw: dict[str, Any] = json.loads(p.read_text())
            for key, val in raw.items():
                if key in {"manager", "proposer", "prover", "verifier", "interpreter", "scout",
                           "referee", "recall", "recall_sub"}:
                    setattr(cfg, key, ModelSpec(**val))
                elif key in {"root", "lean_dir", "db_path", "log_dir", "papers_dir"}:
                    setattr(cfg, key, Path(val).expanduser())
                elif key == "open_problems_md":
                    setattr(cfg, key, Path(val).expanduser() if val else None)
                elif hasattr(cfg, key):
                    setattr(cfg, key, val)
                else:
                    raise ValueError(f"unknown config key: {key}")
        cfg.db_path.parent.mkdir(parents=True, exist_ok=True)
        cfg.log_dir.mkdir(parents=True, exist_ok=True)
        return cfg
