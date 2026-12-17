import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiDescendants

/-!
# bonsai_fringe_leaf_total

Topic: combinatorics   Node: 45eef477b159

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Auxiliary step for comparing hook moments by the sizes of omitted descendant subtrees.

Sum, over all inclusive descendant subtrees of size k, the numbers of vertices in them whose own descendant sets have size one.
-/

noncomputable def bonsai_fringe_leaf_total {n : ℕ} (A : Fin n → Fin n → Prop) (k : ℕ) : ℕ := ∑ x ∈ Finset.univ.filter (fun x => (bonsai_descendants A x).card = k),
    ((bonsai_descendants A x).filter (fun y => (bonsai_descendants A y).card = 1)).card
