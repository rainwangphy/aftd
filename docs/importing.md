# Importing Lean proofs written by others

`aftd import` moves Lean proofs from other people's repositories into the knowledge base: **the source is pinned to a commit,
recompiled locally, and only counts if it passes** (`aftd/kb/lean_import.py`). Like `aftd add`, the spec is a JSON
list, with a few extra fields per entry saying where this Lean comes from:

```json
[{"name": "imo1964_p1b", "kind": "theorem", "topic": "elementary_number_theory",
  "statement": "theorem imo1964_p1b (n : ℕ) : ¬ 7 ∣ (2^n + 1)",
  "proof": ":= by ...",
  "informal": "...", "provenance": "literature", "source": "IMO 1964, Problem 1(b)",
  "repo": "https://github.com/dwrensha/compfiles",
  "commit": "47b19bbfe5f38dc49379a6b53008d2909c4d71c5",
  "path": "Compfiles/Imo1964P1.lean",
  "from": "Imo1964P1.imo1964_p1b"}]
```

* **Provenance is checked by code, not by declaration.** The commit must be a full 40-character hash (branches and tags move).
  By name (`from` gives the original name, and may be `{our name: original name}` to cover helpers), the code
  finds each declaration to be compiled in the cited file, strips comments and formatting, and compares them one by one: **verbatim** (unchanged),
  **adapted** (changed in order to compile here; the diff is saved and can be expanded on the website), **added** (written
  here, absent from the original file). The main declaration must be found in the original file, otherwise it is not an import.
* **Authors and license.** The author is taken from the `Authors:` in the file header, and the license from the `LICENSE` of that commit
  (if the spec states one, it must agree with `LICENSE`). Modules are published to a public repository, so only permissive licenses are accepted
  (Apache-2.0, MIT, BSD, ISC, CC0, Unlicense, CC-BY-4.0); others need
  `--license-note "why this is allowed"`, with the reason recorded. The copyright lines are written verbatim into the module header.
* **The provenance label is unchanged, with an extra layer "who wrote the Lean".** `provenance` still says whose result it is (default
  `literature`, and `source` defaults to that repository); imported material cannot be labeled `original`.
  `meta["lean_from"]` records the repository, commit, file, author, copyright, license, the other side's toolchain,
  the Lean/Mathlib we compiled with, and the comparison result of every declaration. The Provenance line in the module header and the website
  (the "imported Lean" badge, the "Lean proof" line on the result page, each declaration linking to its line in the original file)
  all state these.
* **Read-only, never executed.** The cited files are data: elaborating Lean can run code, so imports containing `#eval`,
  `run_cmd`, `initialize`, `elab`/`macro`/`syntax`, `@[extern]`, `IO`, or `unsafe` are
  rejected before Lean sees them. The other side's project is never built; only the declarations we moved over are compiled.
* **Compute budget.** Over-budget ones are rejected before Lean is run: more than `import_max_lines` (2000) non-empty lines,
  or a `set_option maxHeartbeats` above `import_max_heartbeats` (4000000; 0 = unlimited,
  always rejected). Elaboration is limited to `import_check_timeout` (600s), and the offline `lake build` to
  `offline_gate_timeout`. `--estimate` only does fetching the files, comparison, license, and budget, without touching Lean;
  use it first to look over what would be compiled.
* **It is still the same gate.** The whole block is first compiled in the REPL (including `#print axioms`), and only if it passes is it entered,
  with no trace left if it fails; then the module is built offline with `lake build` as usual, and only if that passes is it recorded as proved. **Only what passes our
  own `lake build` is entered**: the REPL has the whole knowledge base loaded, while building a module alone has only its
  dependencies, so there are cases where the REPL passes and `lake build` does not (for example `open`ing a namespace that is not in the dependencies).
  Such an imported entry, theorem or definition alike, leaves nothing behind, and the name is not retired; fix the spec and rerun.
  (A statement that was already in the library before the import is the exception: it stays, `lean_from` is removed, it is assigned to claude,
  and no never-compiled proof is hung there in someone else's name.) Others' proofs are often written for a different Mathlib and must be changed before they compile:
  change them in the spec, and the diff is automatically recorded and made public.

* **File context is written out and does not count as a change.** A declaration in the original file depends on the
  `open`, `variable`, `include`, `set_option`, local notation, etc. in effect at its position. On import, these commands are written verbatim in front of the declaration
  as `cmd in` prefixes (the spec's `context` field lists them), Lean handles them under the same
  rules, the comparison strips only these prefixes, and each one must actually appear in the original file; writing the namespace into the
  name, dropping `private` (each node is a separate module), and giving an anonymous instance the
  name Lean assigns it (`from` points to the original place with `"@path:line"`) likewise do not count as changes. Any other difference is recorded as
  adapted. A file-level `set_option maxHeartbeats 0` (unlimited) is not copied. Three more cases do not count as changes either:
  a relative `open X` written inside `namespace A` in the original file is written as the `open A.X` it actually opens; the other project's
  own `autoImplicit` / `relaxedAutoImplicit` (on by default in Lean, off in our lakefile),
  after checking the other side's lakefile, are written out as `set_option … in`; a global `attribute [instance] …`
  is not context for later declarations but goes into the same module as the declaration it decorates (with the full name), and anything that imports
  this module gets it, just as importing that file does in the original project; this line is also recorded separately, linking to the original file.

Unit tests are in `tests/test_lean_import.py` (seconds, no Lean needed, no network).

## Importing from TCSlib

[TCSlib](https://github.com/Shilun-Allan-Li/tcslib) (Apache-2.0) ships a per-declaration dependency graph
`dep_graph.json` computed by Lean. `scripts/lib_spec.py` uses it to take out the whole dependency closure of the specified results,
and in dependency order generates one `aftd import` entry per declaration (context prefixes, `depends_on`, topic,
provenance; the requested results and all definitions are labeled `literature`, the rest `lemma`; informal statements are taken from TCSlib's own
dataset). When a file has no `Authors:` line, the author is taken to be the git committers of that file up to this commit (names
only, noting that they come from git history). The dependency graph comes from `.ilean`, which occasionally attributes a reference to the wrong declaration; the script keeps only the
dependencies Lean could permit (earlier in the same file, or in an imported module).

```bash
git clone https://github.com/Shilun-Allan-Li/tcslib ~/src/tcslib     # treated as data only
python3 scripts/lib_spec.py ~/src/tcslib names.txt -o tcslib.json  # names.txt: one Lean name per line
python3 -m aftd import tcslib.json --estimate                        # no Lean is run
python3 -m aftd import tcslib.json                                   # compile and enter
```

Each entry in the spec can be given `"clone": "~/src/tcslib"` to read files from a local clone without accessing GitHub.
Entries already in the knowledge base are skipped on rerun, so after a failure just fix the spec and rerun.
