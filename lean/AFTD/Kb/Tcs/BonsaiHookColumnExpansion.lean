import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookExcessBound
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.BonsaiPruningColumnSpec
import AFTD.Kb.Tcs.BonsaiPruningColumn
import AFTD.Kb.Tcs.BonsaiFringeCount

/-!
# bonsai_hook_column_expansion

Topic: combinatorics   Node: a32d8920a2dc

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Ancestor union calculation, experiments 66034 and 66035.

Suppose k<n and every subtree of size at least n−k has at most e more strict ancestors than leaves outside it. For each number j of missed vertices, the column of raw hook coefficients through deficit k is the beginning of a polynomial with nonnegative integer coefficients of degree at most 2j+e multiplied by (1+X) to the power max(0,n−j−L−e), where L counts leaves.
-/

theorem bonsai_hook_column_expansion {n k e : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hk : k < n) (ha : bonsai_hook_excess_bound A k e)
    (j : ℕ) : ∃ P : Polynomial ℕ, P.natDegree ≤ 2*j+e ∧
      ∀ i : ℕ, i ≤ k → (bonsai_hook_row A (n-i)).coeff j =
        (((P * (Polynomial.X + 1)^(n-j-bonsai_fringe_count A 1-e)).coeff i : ℕ) : ℤ) := by
  exact ⟨_,bonsai_pruning_column_spec hA hk ha j⟩
