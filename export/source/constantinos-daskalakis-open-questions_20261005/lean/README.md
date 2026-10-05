Standalone Lean 4 + Mathlib proofs of the results in this paper. These are the same files the kernel checked on 2026-10-05; the declarations are also in the knowledgebase under lean/AFTD/Kb/.

Check a file from the repository's Lean project:

    cd lean && lake env lean ../export/source/constantinos-daskalakis-open-questions_20261005/lean/<File>.lean

Each file ends with `#print axioms` lines. The expected output is only [propext, Classical.choice, Quot.sound]. There is no sorry and no native_decide.
