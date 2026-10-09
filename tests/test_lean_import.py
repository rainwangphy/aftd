"""Lean proofs written by someone else: the citation, the comparison with the
original, the license, the budget, and how the site shows it.

Run with `python3 tests/test_lean_import.py`. No Lean, no network: the cited
repository is a local git repository made here, read through `clone`.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "platform" / "web"))
sys.path.insert(0, str(ROOT / "platform" / "tests"))
sys.path.insert(0, str(ROOT / "scripts"))

from aftd.cli import cmd_import  # noqa: E402
from aftd.config import Config  # noqa: E402
from aftd.kb import lean_import as li  # noqa: E402
from aftd.kb import provenance  # noqa: E402
from build import lean_from_html, provenance_badge  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    if not cond:
        FAILS += 1


FILE = """\
/-
Copyright (c) 2024 Ada Lovelace. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ada Lovelace, Alan Turing
-/
import Mathlib

/-!
# Some results
end of the module doc, which is not an `end`
-/

namespace Foo

/-- The doubling map. -/
def double (n : ℕ) : ℕ := 2 * n

@[simp]
lemma double_zero : double 0 = 0 := by
  simp [double]

theorem double_add (a b : ℕ) : double (a + b) = double a + double b := by
  -- unfold, then ring
  unfold double
  ring

def fib : ℕ → ℕ
| 0 => 0
| 1 => 1
| n + 2 => fib n + fib (n + 1)

snip begin

problem odd_plus_one (n : ℕ) (h : n % 2 = 1) : (n + 1) % 2 = 0 := by
  omega

snip end

end Foo

theorem _root_.top_level : True := trivial
"""

BAR = """\
import Mathlib

namespace Bar

variable {n : ℕ}

open Finset

  /-- Indented, as some files are. -/
  def sq (k : ℕ) : ℕ := k * k

  lemma sq_zero : sq 0 = 0 := by
  rfl

/-- The statement goes on at column 0; the doc mentions a
theorem). That line is prose. -/
theorem card_le (s : Finset (Fin n)) :
s.card ≤ n := by
  simpa using s.card_le_univ

def count : List ℕ → ℕ
  | [] => 0
  | _ :: t => count t + 1

instance : Inhabited (Fin (n + 1)) := ⟨0⟩

end Bar
"""

QUX = """\
namespace Outer

namespace Rect
def r : ℕ := 1
end Rect

open Rect

class C (α : Type) where
  fin : Fintype α

attribute [instance] C.fin

attribute [simp] Rect.r C.fin

end Outer
"""

APACHE = "                                 Apache License\n                           Version 2.0, January 2004\n"


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True,
                          text=True).stdout.strip()


def make_repo() -> tuple[Path, str]:
    repo = Path(tempfile.mkdtemp()) / "upstream"
    (repo / "Src").mkdir(parents=True)
    (repo / "Src" / "Foo.lean").write_text(FILE)
    (repo / "Src" / "Bar.lean").write_text(BAR)
    (repo / "LICENSE").write_text(APACHE)
    (repo / "lean-toolchain").write_text("leanprover/lean4:v4.20.0\n")
    git(repo, "init", "-q")
    git(repo, "add", ".")
    git(repo, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "init")
    return repo, git(repo, "rev-parse", "HEAD")


def main() -> int:
    repo, commit = make_repo()
    cache = Path(tempfile.mkdtemp())
    url = "https://github.com/ada/foo"

    print("the citation")
    for bad, what in (("main", "a branch"), (commit[:12], "a short commit")):
        try:
            li.fetch(url, bad, ["Src/Foo.lean"], clone=str(repo), cache=cache)
            check(f"{what} is refused", False)
        except li.ImportRefused as e:
            check(f"{what} is refused", "40-hex" in str(e), str(e))
    try:
        li.fetch(url, commit, ["../etc/passwd"], clone=str(repo), cache=cache)
        check("a path outside the repository is refused", False)
    except li.ImportRefused:
        check("a path outside the repository is refused", True)
    try:
        li.fetch(url, commit, ["Src/Missing.lean"], clone=str(repo), cache=cache)
        check("a file not at that commit is refused", False)
    except li.ImportRefused as e:
        check("a file not at that commit is refused", "does not exist" in str(e), str(e))
    src = li.fetch(url, commit, ["Src/Foo.lean"], clone=str(repo), cache=cache)
    check("the file is read at the commit", src.files["Src/Foo.lean"] == FILE)
    check("the license is read off LICENSE", li.license_of(src.license_text) == "Apache-2.0")
    check("their toolchain is recorded", src.toolchain == "leanprover/lean4:v4.20.0")
    check("the permalink names the commit",
          li.permalink(url, commit, "Src/Foo.lean", 7)
          == f"https://github.com/ada/foo/blob/{commit}/Src/Foo.lean#L7")
    check("another host has no permalink", li.permalink("https://example.org/x", commit, "a") == "")
    check("authors and copyright come from the header",
          li.header_of(FILE) == ("Copyright (c) 2024 Ada Lovelace. All rights reserved.",
                                 "Ada Lovelace, Alan Turing"))

    print("reading the file")
    by = {b.qualified: b for b in src.blocks}
    check("declarations are found with their namespace",
          set(by) == {"Foo.double", "Foo.double_zero", "Foo.double_add", "Foo.fib",
                      "Foo.odd_plus_one", "top_level"}, str(sorted(by)))
    check("a line number is the declaration's, not its doc comment's",
          by["Foo.double"].line == FILE.splitlines().index("def double (n : ℕ) : ℕ := 2 * n") + 1,
          str(by["Foo.double"].line))
    check("an attribute stays with its declaration", "@[simp]" in by["Foo.double_zero"].text)
    check("match arms at column 0 stay with their definition", "n + 2 =>" in by["Foo.fib"].text)
    check("a command of a problem collection ends the declaration before it",
          "snip" not in by["Foo.fib"].text and "snip" not in by["Foo.odd_plus_one"].text)
    check("`end` inside a doc comment closes nothing", by["Foo.fib"].qualified == "Foo.fib")

    print("comparing with the original")
    ours = (
        "@[simp] lemma double_zero : double 0 = 0 := by\n    simp   [double]  -- same\n\n"
        "theorem double_add (a b : ℕ) : Foo.double (a + b) = Foo.double a + Foo.double b := by\n"
        "  unfold Foo.double\n  ring\n\n"
        "theorem my_helper : 1 = 1 := rfl\n\n"
        "theorem odd_succ (n : ℕ) (h : n % 2 = 1) : (n + 1) % 2 = 0 := by\n  omega"
    )
    recs = {r["name"]: r for r in li.compare(src, ours, {"odd_succ": "Foo.odd_plus_one"})}
    check("layout and comments are not changes", recs["double_zero"]["status"] == "verbatim")
    dropped = li.compare(src, "lemma double_zero : double 0 = 0 := by simp [double]", {})
    check("a dropped attribute is a change", dropped[0]["status"] == "adapted")
    check("a rename with `from` and `problem` read as `theorem` are verbatim",
          recs["odd_succ"]["status"] == "verbatim" and recs["odd_succ"]["from"] == "Foo.odd_plus_one",
          str(recs["odd_succ"]))
    check("a real change is adapted, with the diff",
          recs["double_add"]["status"] == "adapted" and "+  unfold Foo.double" in recs["double_add"]["diff"],
          recs["double_add"].get("diff", ""))
    check("a declaration not in the source is added here", recs["my_helper"]["status"] == "added")

    print("files as they are written")
    bar = li.fetch(url, commit, ["Src/Bar.lean"], clone=str(repo), cache=cache)
    bb = {b.qualified or f"@{b.line}": b for b in bar.blocks}
    check("an indented declaration is its own declaration",
          {"Bar.sq", "Bar.sq_zero"} <= set(bb) and "sq_zero" not in bb["Bar.sq"].text, str(sorted(bb)))
    check("a statement going on at column 0 stays with its declaration",
          "s.card ≤ n" in bb["Bar.card_le"].text)
    check("a keyword in a doc comment starts nothing", "Bar.card_le" in bb and len(bb) == 5, str(sorted(bb)))
    inst = [b for b in bar.blocks if not b.name]
    check("an anonymous instance is found by its line",
          len(inst) == 1 and li.find(bar, f"@Src/Bar.lean:{inst[0].line}") is inst[0])
    ctx = ["variable {n : ℕ}", "open Finset"]
    ours = ("variable {n : ℕ} in\nopen Finset in\n"
            "theorem Bar.card_le (s : Finset (Fin n)) :\ns.card ≤ n := by\n  simpa using s.card_le_univ\n\n"
            "def Bar.count : List ℕ → ℕ\n  | [] => 0\n  | _ :: t => count t + 1\n\n"
            "instance Bar.instInhabitedFinHAddNatOfNat : Inhabited (Fin (n + 1)) := ⟨0⟩")
    got = {r["name"]: r for r in li.compare(bar, ours, {"Bar.instInhabitedFinHAddNatOfNat":
                                                           f"@Src/Bar.lean:{inst[0].line}"}, ctx)}
    check("the file context written out is not a change", got["Bar.card_le"]["status"] == "verbatim",
          got["Bar.card_le"].get("diff", ""))
    check("a recursive call by the short name is the same text", got["Bar.count"]["status"] == "verbatim",
          got["Bar.count"].get("diff", ""))
    check("naming an anonymous instance is not a change",
          got["Bar.instInhabitedFinHAddNatOfNat"]["status"] == "verbatim")
    extra = li.compare(bar, "set_option maxHeartbeats 400000 in\n" + ours.split("\n\n")[0].split("in\n", 2)[2], {}, [])
    check("a prefix that is not the file's context is a change", extra[0]["status"] == "adapted")
    check("context that is not in the file is reported",
          li.missing_context(bar, ctx + ["open Nat"]) == ["open Nat"])

    print("what holds beyond a declaration: namespaces, project options, global attributes")
    qux = li.Source(repo="x", commit="0" * 40, files={"Q.lean": QUX})
    qux.blocks = li.blocks(QUX, "Q.lean")
    qux.options = li.project_options("")
    check("an `open` written in full is the one the namespace resolved",
          li.missing_context(qux, ["open Outer.Rect"]) == [])
    check("... but not one under a namespace the file is not in",
          li.missing_context(qux, ["open Other.Rect"]) == ["open Other.Rect"])
    check("... and opening the namespaces the file stands in is what they had there",
          li.missing_context(qux, ["open Outer"]) == [])
    check("... but not a namespace the file never enters",
          li.missing_context(qux, ["open Inner Outer"]) == ["open Inner Outer"])
    check("the project's autoImplicit (Lean's default) is its files' context",
          li.missing_context(qux, ["set_option autoImplicit true",
                                   "set_option relaxedAutoImplicit true"]) == [])
    check("... and not the opposite", li.missing_context(qux, ["set_option autoImplicit false"])
          == ["set_option autoImplicit false"])
    qux.options = li.project_options("lean_lib X where\n  leanOptions := #[⟨`autoImplicit, false⟩]")
    check("a lakefile.lean that turns it off is read",
          li.missing_context(qux, ["set_option autoImplicit true"]) == ["set_option autoImplicit true"])
    check("so is a lakefile.toml", li.project_options("[leanOptions]\nautoImplicit = false\n")
          ["autoImplicit"] == "false")
    ours_c = ("class Outer.C (α : Type) where\n  fin : Fintype α\n\n"
              "attribute [instance] Outer.C.fin\n\nattribute [simp] Outer.C.fin\n\n"
              "attribute [instance] Outer.C.nope")
    got = li.compare(qux, ours_c, {}, [])
    check("a class and its global attributes are each recorded",
          [r["status"] for r in got] == ["verbatim", "verbatim", "adapted", "added"], str(got))
    check("an attribute is cited at its line, written in full",
          got[1]["line"] == QUX.splitlines().index("attribute [instance] C.fin") + 1
          and got[1]["name"] == "attribute [instance] Outer.C.fin")
    check("one given to fewer names than the original carries the diff",
          "Rect.r C.fin" in got[2].get("diff", ""))
    check("a local attribute, or one with `in`, holds only where it stands",
          li.global_attribute("attribute [local instance] C.fin") is None
          and li.global_attribute("attribute [instance] C.fin in") is None)

    print("the TCSlib spec generator")
    import lib_spec as ts
    check("a type that opens a line with an absolute value is not a match arm",
          ts.split_decl("lemma a (x : ℤ) :\n    |x| = |x| := by rfl", False)[1] == ":= by rfl")
    check("a match arm is", ts.split_decl("def f : ℕ → ℕ\n  | 0 => 0\n  | n + 1 => n", True)[1]
          .startswith("| 0 => 0"))
    check("so is a constructor", ts.split_decl("inductive L\n  | pos : L\n  | neg : L", True,
                                               inductive=True)[1] == "| pos : L\n  | neg : L")
    check("a `let` in the type keeps its `:=`",
          ts.split_decl("lemma a :\n    let x : ℕ := 1\n    x = 1 := by rfl", False)[1] == ":= by rfl")
    check("a `match` in the type keeps its arms",
          ts.split_decl("theorem a (n : ℕ) :\n    (match n with\n      | 0 => 0\n      | _ => 0) = 0 := by\n"
                        "  cases n <;> rfl", False)[1].startswith(":= by"))
    check("... also unparenthesised",
          ts.split_decl("theorem a (n : ℕ) : f n =\n    match n with\n    | 0 => 0\n    | _ => 1 := rfl",
                        False)[1] == ":= rfl")
    items = [
        {"name": "B.deviate", "statement": "def B.deviate : ℕ", "body": ":= 1", "depends_on": [],
         "context_notes": []},
        {"name": "B.best", "statement": "open B in\ndef B.best [Preorder V] (u : ℕ → V) : Prop",
         "body": ":= deviate = deviate", "depends_on": ["B.deviate"], "context_notes": []},
    ]
    ts.untangle_names(items, {"deviate", "V"})
    check("a name opened from a namespace is written in full when the root has it too",
          items[1]["body"] == ":= B.deviate = B.deviate", items[1]["body"])
    check("an auto-bound implicit named like a root declaration is renamed",
          "[Preorder V']" in items[1]["statement"] and "→ V')" in items[1]["statement"], items[1]["statement"])
    check("an `open` is written in full, the innermost that exists",
          ts.fit_context(["open Rect"], {"Outer.Rect"}, {"Outer", "Outer.Rect"},
                         ["Outer", "Inner"], {"Outer", "Outer.Rect"}) == ["open Outer.Rect"])
    attrs = []
    ts.read_file(QUX, attrs)
    unproved = [{"name": "a", "statement": "theorem a : True", "proof": ":= by sorry", "depends_on": []},
                {"name": "b", "statement": "theorem b : True", "proof": ":= a", "depends_on": ["a"]},
                {"name": "c", "statement": "def c : ℕ", "body": ":= 1 -- not sorry", "depends_on": []}]
    kept, gone = ts.drop_unproved(unproved)
    check("what has a `sorry` upstream is left out, with what depends on it",
          [i["name"] for i in kept] == ["c"] and gone == ["a", "b"])
    item = {"name": "BooleanAnalysis.sum_chiS", "statement": "lemma BooleanAnalysis.sum_chiS : True",
            "proof": ":= by\n    simp [hi]", "context_notes": []}
    check("an adaptation applies where its text is", ts.adapt(item) == ""
          and item["proof"].endswith("simp [hi, boolToSign]") and item["context_notes"])
    moved = {"name": "BooleanAnalysis.sum_chiS", "statement": "lemma BooleanAnalysis.sum_chiS : True",
             "proof": ":= by simp", "context_notes": []}
    check("... and is a problem where it is not, rather than skipped", "expects" in ts.adapt(moved))
    ren = {"name": "x", "statement": "theorem x : True", "proof": ":= by rw [measureReal_univ_eq_one]; "
           "exact MeasureTheory.measureReal_univ_eq_one", "context_notes": []}
    ts.rename_mathlib(ren)
    sw = {"name": "y", "statement": "theorem y : True", "proof": ":= (add_le_add_left h a).trans (add_le_add_right h' b)",
          "context_notes": []}
    ts.rename_mathlib(sw)
    check("add_le_add_left and _right, whose meanings Mathlib exchanged, are exchanged",
          sw["proof"] == ":= (add_le_add_right h a).trans (add_le_add_left h' b)")
    check("a Mathlib lemma renamed since is called by its name of today, namespace kept",
          ren["proof"] == ":= by rw [probReal_univ]; exact MeasureTheory.probReal_univ" and ren["context_notes"])
    from aftd.lean.env import Diagnostic, LeanEnv
    ax = LeanEnv._axioms([Diagnostic("information", 1, 0, "'A.ball'_disjoint' depends on axioms: [propext]"),
                          Diagnostic("information", 2, 0, "'B.f'' does not depend on any axioms")])
    check("`#print axioms` is read for a name with a prime in it",
          ax == {"A.ball'_disjoint": ["propext"], "B.f'": []}, str(ax))
    check("global attributes are not file context",
          [(a.attrs, a.names) for a in attrs] == [("instance", ["C.fin"]), ("simp", ["Rect.r", "C.fin"])])

    print("what may be compiled")
    from aftd.lean.source import banned_constructs
    check("a comment that mentions `native_decide` is not code",
          banned_constructs("theorem t : True := by\n  -- it used native_decide once\n  trivial") == []
          and banned_constructs("theorem t : 2 + 2 = 4 := by native_decide") != [])
    clean = "theorem t : 1 + 1 = 2 := by norm_num"
    check("an ordinary proof is within budget", li.refusals(clean, 2000, 4000000) == [])
    for code, what in (("#eval IO.println 1", "#eval"), ("run_cmd pure ()", "run_cmd"),
                       ("elab \"x\" : tactic => pure ()", "elab"),
                       ("initialize foo : IO.Ref Nat ← IO.mkRef 0", "initialize"),
                       ("@[extern \"f\"] def f : Nat := 0", "extern")):
        check(f"{what} is refused", li.refusals(f"{code}\n{clean}", 2000, 4000000) != [])
    check("#eval in a comment is not code", li.refusals(f"-- #eval 1\n{clean}", 2000, 4000000) == [])
    quote = 'local macro "✓[" c:term "]" body:doElem : doElem => `(doElem| do TimeM.tick $c; $body:doElem)'
    check("a macro that is one quotation of its own arguments is notation",
          li.refusals(f"{quote}\n{clean}", 2000, 4000000) == [])
    for code, what in (('macro "x" : term => `($(Lean.mkIdent `foo))', "a macro splicing a computed term"),
                       ('macro "x" : term => do `(1)', "a macro with code of its own")):
        check(f"{what} is refused", li.refusals(f"{code}\n{clean}", 2000, 4000000) != [])
    check("unlimited heartbeats are refused",
          li.refusals(f"set_option maxHeartbeats 0 in\n{clean}", 2000, 4000000) != [])
    check("heartbeats over the budget are refused",
          li.refusals(f"set_option maxHeartbeats 8000000 in\n{clean}", 2000, 4000000) != [])
    check("heartbeats within it are not",
          li.refusals(f"set_option maxHeartbeats 400000 in\n{clean}", 2000, 4000000) == [])
    check("too many lines are refused", li.refusals("\n".join([clean] * 30), 20, 0) != [])

    print("the record")
    lf = li.record(src, list(recs.values()), authors="Ada Lovelace, Alan Turing",
                   copyright="Copyright (c) 2024 Ada Lovelace. All rights reserved.",
                   license="Apache-2.0", compiled_against="leanprover/lean4:v4.33.1, Mathlib v4.33.1",
                   date="2026-10-07")
    meta = {"provenance": "literature", "source": "Lovelace 2024, Thm 1", "lean_from": lf}
    check("a complete import record is accepted", provenance.check(meta) == "", provenance.check(meta))
    check("an import is never original",
          "not original" in provenance.check({**meta, "provenance": "original"}))
    check("an import needs its license",
          "license" in provenance.check({**meta, "lean_from": {**lf, "license": ""}}))
    check("an import where nothing was found is refused",
          provenance.check({**meta, "lean_from": {**lf, "decls": [{"name": "x", "status": "added"}]}}) != "")
    head = provenance.header_line(meta)
    check("the module header names authors, commit, license and what was changed",
          all(x in head for x in ("Ada Lovelace, Alan Turing", commit, "Apache-2.0",
                                  "2 verbatim, 1 adapted, 1 added here")), head)
    check("the header is one line and closes no comment", "\n" not in head and "-/" not in head)

    print("the site")
    hostile = {**lf, "authors": "<script>x</script>", "url": "javascript:alert(1)"}
    html = lean_from_html(hostile)
    check("authors are escaped", "<script>" not in html)
    check("only https links are made", "javascript:" not in html)
    html = lean_from_html(lf)
    check("each declaration links to its line at the commit",
          f"/blob/{commit}/Src/Foo.lean#L" in html and "adapted" in html and "<details>" in html)
    check("the card says the Lean was imported",
          any("imported Lean" in b for b in provenance_badge({"provenance": "literature", "lean_from": lf})))

    print("aftd import --estimate")
    tmp = Path(tempfile.mkdtemp())
    cfg = Config()
    cfg.db_path = tmp / "kb.sqlite3"
    item = {"name": "odd_succ", "kind": "theorem", "topic": "t",
            "statement": "theorem odd_succ (n : ℕ) (h : n % 2 = 1) : (n + 1) % 2 = 0",
            "proof": ":= by\n  omega", "repo": url, "commit": commit, "path": "Src/Foo.lean",
            "from": "Foo.odd_plus_one", "clone": str(repo)}
    args = argparse.Namespace(estimate=True, show_diff=False, license_note="", daily=False,
                              roundtrip=False, origin="operator:import", override_memory="")

    def run(items):
        (tmp / "spec.json").write_text(json.dumps(items))
        args.spec = str(tmp / "spec.json")
        return cmd_import(args, cfg)

    check("a proof found in its file is ready", run([item]) == 0)
    check("one not in the file is refused", run([{**item, "from": "Foo.nothing"}]) == 1)
    check("a license that disagrees with LICENSE is refused", run([{**item, "license": "MIT"}]) == 1)
    check("one with `#eval` is refused",
          run([{**item, "proof": ":= by\n  omega\n#eval IO.println 1"}]) == 1)
    (repo / "LICENSE").write_text("All rights reserved.\n")
    git(repo, "commit", "-qam", "closed")
    closed = git(repo, "rev-parse", "HEAD")
    check("an unrecognised license is refused", run([{**item, "commit": closed}]) == 1)
    args.license_note = "the authors agreed by email, 2026-10-07"
    check("... unless the operator records why it may be used",
          run([{**item, "commit": closed, "license": "LicenseRef-permission"}]) == 0)

    check("notation helpers may switch the precheck and hygiene off and back",
          li.syntax_only("set_option quotPrecheck false\nset_option hygiene false\n"
                         "local notation x \"≤[\" i \"]\" y => (IST i).le x y\nset_option hygiene true")
          and not li.syntax_only("set_option maxHeartbeats 0"))

    print("\nmodule names")
    from aftd.lean import module_of
    check("a Greek suffix is spelled out, so mono_δ and mono_ε are two modules",
          (module_of("IsPACLearnerFor.mono_δ", "tcs"), module_of("IsPACLearnerFor.mono_ε", "tcs"))
          == ("AFTD.Kb.Tcs.IsPACLearnerForMonoDelta", "AFTD.Kb.Tcs.IsPACLearnerForMonoEpsilon"))
    check("a leading ω is kept", module_of("ωSequence.cons") == "AFTD.Kb.OmegaSequenceCons",
          module_of("ωSequence.cons"))
    check("a subscript digit is a digit", module_of("x₁_le") == "AFTD.Kb.X1Le", module_of("x₁_le"))
    check("ASCII names are unchanged", module_of("myhill_nerode_iff'", "tcs")
          == "AFTD.Kb.Tcs.MyhillNerodeIff'")

    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILED")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
