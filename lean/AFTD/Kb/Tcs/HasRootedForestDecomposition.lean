import AFTD.Prelude
import AFTD.Kb.Tcs.IsRootedForestDecomposition

/-!
# HasRootedForestDecomposition

Topic: combinatorics   Node: 739c747ab335

Provenance: helper lemma. step towards op_3926_coherent_2_coloring_vertex_deletions

C admits a rooted forest decomposition at A if its edge set can be split into two rooted forests whose root sets partition A.
-/

/-- Existence of a rooted forest decomposition of C rooted at A. -/
def HasRootedForestDecomposition {W : Type*} (C : SimpleGraph W) (A : Set W) : Prop := ∃ F₁ F₂ S₁ S₂, IsRootedForestDecomposition C A F₁ F₂ S₁ S₂
