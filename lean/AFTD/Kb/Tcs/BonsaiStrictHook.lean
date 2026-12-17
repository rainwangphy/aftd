import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiDescendants

/-!
# bonsai_strict_hook

Topic: combinatorics   Node: 64b404deacba

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Auxiliary step for comparing hook moments by the sizes of omitted descendant subtrees.

Sum over m-element vertex sets S. Divide the number of descendant sets strictly containing S by the number which are not strict subsets of the complement of S. Both counts are over vertices, with rational division.
-/

noncomputable def bonsai_strict_hook {n : ℕ} (A : Fin n → Fin n → Prop) (m : ℕ) : ℚ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
    ((Finset.univ.filter (fun x => S ⊂ bonsai_descendants A x)).card : ℚ) /
    ((Finset.univ.filter (fun x => ¬ bonsai_descendants A x ⊂ Sᶜ)).card : ℚ)
