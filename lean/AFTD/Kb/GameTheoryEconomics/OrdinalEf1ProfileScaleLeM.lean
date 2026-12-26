import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileScale

/-!
# ordinal_ef1_profile_scale_le_m

Topic: fair_division   Node: e710a6159dd8

Provenance: original. Related work: arXiv:2612.18859 §2; OP-4471

For all natural numbers m, L, K, and h, the profile tradeoff scale ordinal_ef1_profile_scale m L K h is less than or equal to (m : ℝ).
-/

/-- The two-ranking recourse scale function B_L(K,h) is bounded above by m. -/
theorem ordinal_ef1_profile_scale_le_m (m L K h : ℕ) :
    ordinal_ef1_profile_scale m L K h ≤ (m : ℝ) := by
  unfold ordinal_ef1_profile_scale
  exact min_le_left _ _
