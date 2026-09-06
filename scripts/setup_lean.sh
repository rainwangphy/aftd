#!/usr/bin/env bash
# Bootstrap the Lean 4 + Mathlib project that acts as the ground-truth verifier.
# Idempotent: safe to re-run.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="$ROOT/lean"

mkdir -p "$LEAN_DIR"
cd "$LEAN_DIR"

if [ ! -f lakefile.toml ] && [ ! -f lakefile.lean ]; then
  echo "==> lake init AFTD math"
  lake init AFTD math
fi

# Keep [leanOptions] in sync with aftd/config.py:Config.lean_options, so the
# persistent REPL and the offline `lake build` accept exactly the same proofs.
python3 - "$LEAN_DIR/lakefile.toml" << 'PYEOF'
import re, sys, pathlib
p = pathlib.Path(sys.argv[1]); s = p.read_text()
want = """[leanOptions]
pp.unicode.fun = true # pretty-prints `fun a \u21a6 b`
autoImplicit = false
relaxedAutoImplicit = false
maxSynthPendingDepth = 3
weak.linter.mathlibStandardSet = false # generated files are not Mathlib-styled
"""
if "autoImplicit = false" not in s:
    s = re.sub(r"\[leanOptions\]\n(?:[^\[\n][^\n]*\n|\n)*", want, s, count=1) \
        if "[leanOptions]" in s else s.rstrip() + "\n\n" + want
    p.write_text(s)
    print("   patched lakefile.toml [leanOptions]")
PYEOF

echo "==> lake update (fetches Mathlib, pins lean-toolchain)"
lake update

echo "==> lake exe cache get (downloads prebuilt Mathlib oleans)"
lake exe cache get

# The agent writes generated declarations under AFTD/Kb/.
mkdir -p AFTD/Kb
if [ ! -f AFTD/Prelude.lean ]; then
  cat > AFTD/Prelude.lean << 'PRELUDE'
/-
AFTD prelude. Every generated knowledge-base node imports this module, so
`import Mathlib` is elaborated once instead of once per node.
-/
import Mathlib
PRELUDE
fi

# The persistent REPL: `import Mathlib` costs ~90s per process, so the agents
# talk to a long-lived REPL instead of spawning `lake env lean` per check.
REPL_DIR="$LEAN_DIR/.lake/repl"
if [ ! -d "$REPL_DIR/.git" ]; then
  echo "==> cloning leanprover-community/repl"
  rm -rf "$REPL_DIR"
  git clone --depth 1 https://github.com/leanprover-community/repl.git "$REPL_DIR"
fi
cp "$LEAN_DIR/lean-toolchain" "$REPL_DIR/lean-toolchain"
echo "==> building the Lean REPL"
( cd "$REPL_DIR" && lake build )

echo "==> lake build AFTD.Prelude"
lake build AFTD.Prelude

echo "==> Lean environment ready at $LEAN_DIR"
lean --version
