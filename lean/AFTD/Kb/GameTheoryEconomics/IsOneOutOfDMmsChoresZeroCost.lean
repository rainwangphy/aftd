import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsOneOutOfDMmsChores
import AFTD.Kb.GameTheoryEconomics.ChorePropShareLeMaximinShare
import AFTD.Kb.GameTheoryEconomics.ChoreMaximinShare
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# is_one_out_of_d_mms_chores_zero_cost

Topic: fair_division   Node: 9334a3c77a27

Provenance: helper lemma. folklore

For any natural numbers n, m, and positive integer d, if all chore costs are zero, then any allocation σ : Fin m → Fin n satisfies is_one_out_of_d_mms_chores d c σ.
-/

/-- Any allocation satisfies 1-out-of-d MMS when all chore costs are zero. -/
theorem is_one_out_of_d_mms_chores_zero_cost (n m d : ℕ) [NeZero d] (c : Fin n → Fin m → ℝ)
    (hc : ∀ i e, c i e = 0) (σ : Fin m → Fin n) :
    is_one_out_of_d_mms_chores d c σ := by
  intro i
  have h1 : additive_valuation (c i) (bundle_of σ i) = 0 := by
    dsimp [additive_valuation]
    simp [hc]
  have h2 : (0 : ℝ) ≤ chore_maximin_share d (c i) := by
    have h3 := chore_prop_share_le_maximin_share d m (c i)
    have h4 : (∑ e : Fin m, c i e) = 0 := by simp [hc]
    rw [h4, zero_div] at h3
    exact h3
  rw [h1]
  exact h2
