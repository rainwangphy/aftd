# The public site

Everything public lives in a separate public repository **[rainwangphy/aftd-platform](https://github.com/rainwangphy/aftd-platform)**,
and the website is at <https://rainwangphy.github.io/aftd-platform/> (GitHub Pages, English): the home page, all
results, **a permanent page per declaration** (statement, proof, dependencies/dependents, `#print axioms`, the community
questions it answers, challenges against it), the community questions page, and the submission guide. People submit questions via **GitHub Issue forms**
(`problem`) or challenge a result (`verdict`), and discussion happens publicly in Issues / Discussions.
The agent implementation exists only in this repository and is not public.

**The public repository is a product of this repository and is never edited by hand.** Its contents all come from here:

| This repository | Public repository |
|---|---|
| `platform/**` (website, forms, workflows, README, programme) | repository root |
| `lean/` lakefile, toolchain, manifest, `AFTD.lean`, `Prelude.lean`, `AFTD/Kb/**` | `lean/` |
| database → `scripts/snapshot.py` | `web/data/kb.json.gz` |

Publishing takes one command:

```bash
python3 scripts/publish.py            # sync + check + commit in ../aftd-platform
git -C ../aftd-platform push          # publish: after the push, CI builds and deploys the site
python3 scripts/publish.py --push     # both steps in one
python3 scripts/publish.py --no-commit  # sync and check only, leaving you to look at the diff
```

Before committing it first runs what the public repository's own CI would run, and does not commit if anything fails: every declaration has a
Lean module, every module is imported by `AFTD.lean` (modules not imported are not checked by `lake build` at all),
every import exists, and `tests/test_web.py` and the site build both pass. Modules deleted/renamed locally are also deleted in the public
repository; other files added by hand in the public repository (LICENSE, CNAME) are left alone. The commit message is generated from the difference between the old and new
snapshots (which declarations were added, grouped by domain), so the public repository's history is a record of what each run added.
Publishing is refused when the public repository has uncommitted changes (`--force` overrides).

To change the website, change `platform/` and then publish. Local preview:

```bash
python3 scripts/snapshot.py                        # -> platform/web/data/kb.json (not committed)
python3 platform/web/build.py --out _site && python3 -m http.server 8765 --directory _site
```

**News.** The News section on the home page (`#news`, not occupying its own navigation entry; the latest 4 entries are expanded and earlier ones are folded under
"Earlier news") is generated from the hand-written `platform/web/news.json`, and is used to announce newly launched features (`"kind": "launch"`) and newly proved
statements (`"kind": "proof"`). Adding an entry means adding an object to `entries`, then publishing as usual:

```json
{"date": "2026-10-02", "kind": "proof", "title": "Catch-Up on {1, …, 11} is a draw",
 "body": "First paragraph.\n\nSecond paragraph, `backticks` are set as code.",
 "declarations": ["catch_up_value_icc_eleven"],
 "links": [{"label": "Open the Knowledgebase", "href": "knowledgebase/"}]}
```

A `proof` entry must list the declarations it announces, and each must be a Lean-verified theorem in the snapshot (axioms clean),
otherwise the build fails outright and publish does not commit: anything that has not passed Lean cannot be called proved in News. `links` is optional,
and an `href` without a protocol is relative to the site root. Entries on the same day are ordered as in the file.

**Moderation is by labels.** A new submission has only the `problem` label, and the website **only counts it and does not show its content** (every attempt
costs tokens, and it does not endorse unreviewed text). Once a maintainer adds `accepted`, it appears on the Problems page;
`declined` / `duplicate`, or closing as "not planned", puts it under Declined. After that the status is
determined by the knowledge base: a node whose `meta["problem"]` equals the issue number counts as a declaration answering it: all proved gives
**Proved**, any stuck gives **Needs help**, otherwise **In progress**. For now the link has to be written by hand:

```bash
sqlite3 state/kb.sqlite3 "UPDATE nodes SET meta=json_set(meta,'$.problem',12) WHERE name='foo'"
```

**Security.** Nothing in an Issue is trusted: `build.py` escapes everything; the workflows never splice issue content into
`run:`; Lean supplied by a submitter is shown only as reference text and is **never elaborated directly** (Lean can execute code
during elaboration: `#eval`, `run_cmd`, `initialize`).

**One-time setup of the public repository**: set it to Public; Settings → Pages → Source choose **GitHub Actions**;
create the labels `problem`, `verdict`, `accepted`, `declined`; enable Discussions.

`platform/web/` uses only the standard library, and the public repository's CI does not install aftd. Tests: `platform/tests/test_web.py`
(forms consistent with the parser, status determination, escaping, unreviewed content not leaking; the public CI runs it before every deployment)
and `tests/test_publish.py` (sync, deleting old modules, the various cases where publishing is refused, commit messages).
