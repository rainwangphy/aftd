import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiFringeCount

/-!
# bonsai_hook_excess_bound

Topic: combinatorics   Node: 905a5bde046e

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Ancestor union calculation, experiments 66034 and 66035.

For each vertex with at least n−k inclusive descendants, its number of strict ancestors plus the number of leaves in its descendant set is at most the total number of leaves plus e. This allows unary stems above the large subtrees.
-/

def bonsai_hook_excess_bound {n : ℕ} (A : Fin n → Fin n → Prop) (k e : ℕ) : Prop :=
  ∀ x, n-k ≤ (bonsai_descendants A x).card →
    (bonsai_descendants (fun y z => A z y) x).card - 1 +
      ((bonsai_descendants A x).filter (fun v => (bonsai_descendants A v).card = 1)).card ≤
        bonsai_fringe_count A 1 + e
