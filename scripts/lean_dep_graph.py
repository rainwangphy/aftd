"""Write `dep_graph.json` for a Lean library that does not ship one.

TCSlib ships a declaration-level dependency graph, read off its `.ilean`
files; `scripts/lib_spec.py` takes the closure of the results to import
from it. Other libraries have none. This builds one from the compiled library
itself: a metaprogram run in the library's own checkout, with its own Lean
and Mathlib, lists every constant of its modules with the constants its type
and value use. That is exact where `.ilean` usage ranges are not: an instance
or a `simp` lemma a proof uses without naming it is in the term.

The output has TCSlib's shape, so the spec generator reads either:

    {"modules": {MODULE: {"directImports": [...],
                          "declarations": {NAME: {"startLine", "endLine", "deps": [...]}}}}}

with lines counted from 0, `startLine` the line of the name. Constants that
are part of another declaration (a structure's fields and constructor, a
definition's `proof_1`, `match_1`, equation lemmas) are folded into it, with
their dependencies.

    lake build                                    # in the library's checkout
    python3 scripts/lean_dep_graph.py CHECKOUT ROOT [-o CHECKOUT/dep_graph.json]

ROOT is the library's root module (`EconCSLib`, `Cslib`). Running `lake env
lean` there reads the library's lakefile; use it on checkouts you trust to
build anyway.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

DUMP = r"""import Lean
import @ROOT@
open Lean Meta

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | .quotInfo _ => "quot"

def usedOf (env : Environment) : ConstantInfo → Array Name
  | .inductInfo i => i.ctors.foldl (init := i.type.getUsedConstants) fun acc c =>
      match env.find? c with
      | some ci => acc ++ ci.type.getUsedConstants
      | none => acc
  | ci => ci.type.getUsedConstants ++
      (ci.value? (allowOpaque := true) |>.map (·.getUsedConstants) |>.getD #[])

#eval show MetaM Unit from do
  let env ← getEnv
  let root := `@ROOT@
  let names := env.header.moduleNames
  let h ← IO.FS.Handle.mk "@OUT@" .write
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := names[idx.toNat]!
    unless root.isPrefixOf m do continue
    let rng ← findDeclarationRanges? n
    let doc ← findDocString? env n
    let used := (usedOf env ci).toList.eraseDups.filter (· != n)
    let deps := used.map fun d =>
      let dm := (env.getModuleIdxFor? d).map (names[·.toNat]!) |>.getD .anonymous
      Json.mkObj [("name", toJson d.toString), ("module", toJson dm.toString)]
    h.putStrLn (Json.mkObj [
      ("name", toJson n.toString), ("module", toJson m.toString), ("kind", toJson (kindOf ci)),
      ("start", toJson (rng.map (·.range.pos.line))), ("end", toJson (rng.map (·.range.endPos.line))),
      ("name_line", toJson (rng.map (·.selectionRange.pos.line))),
      ("instance", toJson (isInstanceCore env n)), ("doc", toJson doc),
      ("deps", Json.arr deps.toArray)]).compress
  for m in names do
    unless root.isPrefixOf m do continue
    let some idx := env.getModuleIdx? m | continue
    let imps := env.header.moduleData[idx.toNat]!.imports.map (·.module.toString)
    h.putStrLn (Json.mkObj [("module_imports", toJson m.toString), ("imports", toJson imps)]).compress
"""


def dump(checkout: Path, root: str, out: Path) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "DepDump.lean"
        src.write_text(DUMP.replace("@ROOT@", root).replace("@OUT@", str(out)))
        r = subprocess.run(["lake", "env", "lean", str(src)], cwd=checkout,
                           capture_output=True, text=True)
        if r.returncode != 0:
            raise SystemExit(f"lake env lean failed:\n{r.stdout}\n{r.stderr}")


def parent_of(name: str, decls: dict) -> str | None:
    """The declaration a constant belongs to: the longest proper prefix of
    its name that is one."""
    parts = name.split(".")
    for k in range(len(parts) - 1, 0, -1):
        p = ".".join(parts[:k])
        if p in decls:
            return p
    return None


# What notation, macros and elaborators compile to: syntax node kinds,
# `macro_rules` and unexpanders. They are not mathematics; the command that
# makes them is carried in the context of the declarations that use it.
META = ("Lean.ParserDescr", "Lean.TrailingParserDescr", "Lean.Macro", "Lean.PrettyPrinter.Unexpander",
        "Lean.Elab.Term.TermElab", "Lean.Elab.Tactic.Tactic", "Lean.Elab.Command.CommandElab",
        "Lean.Syntax", "Lean.Parser", "Lean.Linter", "Lean.Elab", "Lean.Meta", "Lean.ToExpr")


def is_meta(r: dict) -> bool:
    return r["name"].startswith("Lean.Parser.Category.") or any(
        d["name"] == m or d["name"].startswith(m + ".") for d in r["deps"] for m in META)


def written(r: dict, lines: list[str]) -> bool:
    """Whether a constant's own name is in the source at its place: what a
    command generates (`deriving`'s instances, `@[ext]`'s `ext_iff`, an
    anonymous instance's name) is not."""
    short = re.escape(r["name"].rsplit(".", 1)[-1].strip("«»"))
    text = "\n".join(lines[r["start"] - 1: r["end"]])
    return bool(re.search(
        r"\b(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)"
        r"(?:\s*\(\s*priority\s*:=[^)]*\))?\s+(?:[^\s(\[{:]*\.)?«?" + short + r"»?(?![\w'!?])", text))


def graph(rows: list[dict], imports: dict[str, list[str]],
          source: dict[str, list[str]] | None = None) -> dict:
    """TCSlib's shape from the dump's rows. `source`: each module's lines,
    to tell what a command generated from what it declares."""
    rows = [r for r in rows if not is_meta(r)]
    ranged = {r["name"]: r for r in rows
              if r["start"] is not None and r["kind"] not in ("ctor", "rec")}
    # A ranged constant inside its parent's range is part of it: a field, a
    # `where` helper, a constructor's equation.
    owner: dict[str, str] = {}
    for n, r in ranged.items():
        p = parent_of(n, ranged)
        while p and p in owner:
            p = owner[p]
        if p and ranged[p]["module"] == r["module"] and ranged[p]["start"] <= r["start"] \
                and r["end"] <= ranged[p]["end"]:
            owner[n] = p
    # What a command generated belongs to the declaration the command makes,
    # the smallest written one around it.
    if source is not None:
        for n, r in ranged.items():
            if n in owner or written(r, source.get(r["module"], [])):
                continue
            around = [(q["end"] - q["start"], m) for m, q in ranged.items()
                      if m != n and m not in owner and q["module"] == r["module"]
                      and q["start"] <= r["start"] and r["end"] <= q["end"]
                      and written(q, source.get(q["module"], []))]
            if around:
                owner[n] = min(around)[1]
    top = {n: r for n, r in ranged.items() if n not in owner}
    deps: dict[str, dict[str, str]] = {n: {} for n in top}
    for r in rows:
        n = r["name"]
        home = n if n in top else owner.get(n) or parent_of(n, top)
        while home in owner:
            home = owner[home]
        if home not in top:
            continue  # generated with no declaration to belong to (derived instances)
        for d in r["deps"]:
            deps[home].setdefault(d["name"], d["module"])
    mods: dict[str, dict] = {m: {"directImports": imps, "declarations": {}} for m, imps in imports.items()}
    for n, r in top.items():
        mods.setdefault(r["module"], {"directImports": [], "declarations": {}})
        mods[r["module"]]["declarations"][n] = {
            "startLine": r["name_line"] - 1,
            "endLine": r["end"] - 1,
            "kind": r["kind"],
            **({"doc": r["doc"]} if r.get("doc") else {}),
            "deps": [{"module": m, "name": d} for d, m in deps[n].items() if d != n],
        }
    # Where each folded constant went, so a use of it is a use of its owner.
    owners = {}
    for r in rows:
        n = r["name"]
        if n in top:
            continue
        home = owner.get(n) or parent_of(n, top)
        while home in owner:
            home = owner[home]
        if home in top:
            owners[n] = home
    return {"exact": True, "owners": owners, "modules": mods}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("checkout", help="the library's checkout, built")
    ap.add_argument("root", help="its root module, e.g. EconCSLib")
    ap.add_argument("-o", "--out", help="default: CHECKOUT/dep_graph.json")
    ap.add_argument("--rows", help="reuse a dump (JSON lines) instead of running Lean")
    args = ap.parse_args()
    checkout = Path(args.checkout).resolve()
    out = Path(args.out or checkout / "dep_graph.json")
    rows_path = Path(args.rows) if args.rows else out.with_suffix(".rows.jsonl")
    if not args.rows:
        dump(checkout, args.root, rows_path.resolve())
    rows, imports = [], {}
    for line in rows_path.read_text().splitlines():
        x = json.loads(line)
        if "module_imports" in x:
            imports[x["module_imports"]] = x["imports"]
        else:
            rows.append(x)
    source = {}
    for m in {r["module"] for r in rows}:
        f = checkout / (m.replace(".", "/") + ".lean")
        source[m] = f.read_text().splitlines() if f.is_file() else []
    g = graph(rows, imports, source)
    out.write_text(json.dumps(g, ensure_ascii=False))
    n = sum(len(m["declarations"]) for m in g["modules"].values())
    print(f"{n} declarations in {len(g['modules'])} modules ({len(rows)} constants) -> {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
