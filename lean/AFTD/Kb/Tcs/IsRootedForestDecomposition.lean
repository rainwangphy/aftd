import AFTD.Prelude
import AFTD.Kb.Tcs.IsRootedForest

/-!
# IsRootedForestDecomposition

Topic: combinatorics   Node: 3b5bca18b639

Provenance: helper lemma. step towards op_3926_coherent_2_coloring_vertex_deletions

An edge partition (F₁, F₂) of C together with a root partition (S₁, S₂) of A is a rooted forest decomposition of C rooted at A if (F₁, S₁) and (F₂, S₂) are rooted forests.
-/

/-- Rooted forest decomposition of C at A: two rooted forests partitioning E(C), with root sets partitioning A. -/
def IsRootedForestDecomposition {W : Type*} (C : SimpleGraph W) (A : Set W)
    (F₁ F₂ : Set (Sym2 W)) (S₁ S₂ : Set W) : Prop := F₁ ∪ F₂ = C.edgeSet ∧ Disjoint F₁ F₂ ∧ S₁ ∪ S₂ = A ∧ Disjoint S₁ S₂ ∧
    IsRootedForest F₁ S₁ ∧ IsRootedForest F₂ S₂
