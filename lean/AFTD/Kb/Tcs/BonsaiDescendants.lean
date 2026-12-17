import AFTD.Prelude

/-!
# bonsai_descendants

Topic: combinatorics   Node: 728823c9e139

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Auxiliary step for comparing hook moments by the sizes of omitted descendant subtrees.

The finite set of vertices y with A x y. For an inclusive ancestor order this is the subtree at x, including x.
-/

noncomputable def bonsai_descendants {n : ℕ} (A : Fin n → Fin n → Prop) (x : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (A x)
