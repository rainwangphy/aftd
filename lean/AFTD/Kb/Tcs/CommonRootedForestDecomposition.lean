import AFTD.Prelude
import AFTD.Kb.Tcs.IsRootedForestDecomposition

/-!
# CommonRootedForestDecomposition

Topic: combinatorics   Node: fd5ffc535078

Provenance: helper lemma. step towards op_3926_coherent_2_coloring_vertex_deletions

C admits a common rooted forest decomposition at A and B if there is a single partition of E(C) into two rooted forests that is simultaneously rooted at A and at B (with root partitions of A and of B respectively).
-/

/-- Common rooted forest decomposition of C simultaneously rooted at A and at B. -/
def CommonRootedForestDecomposition {W : Type*} (C : SimpleGraph W) (A B : Set W) : Prop := ∃ F₁ F₂ A₁ A₂ B₁ B₂,
    IsRootedForestDecomposition C A F₁ F₂ A₁ A₂ ∧
      IsRootedForestDecomposition C B F₁ F₂ B₁ B₂
