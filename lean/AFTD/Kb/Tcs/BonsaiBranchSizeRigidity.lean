import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiBranchMatch

/-!
# bonsai_branch_size_rigidity

Topic: combinatorics   Node: f17eabd1f735

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Auxiliary step for comparing hook moments by the sizes of omitted descendant subtrees.

For any two proper descendant subtrees of equal size, one from each order, there is a permutation matching the whole first branch to the second and sending its root to the other root.
-/

def bonsai_branch_size_rigidity {n : ℕ} (A B : Fin n → Fin n → Prop) : Prop := ∀ x y, (bonsai_descendants A x).card < n →
    (bonsai_descendants A x).card = (bonsai_descendants B y).card →
    ∃ g : Equiv.Perm (Fin n), g x = y ∧ bonsai_branch_match A B g x
