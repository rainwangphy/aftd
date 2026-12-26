import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileScale

/-!
# ordinal_ef1_profile_scale_nonneg

Topic: fair_division   Node: d47a4c24a908

Provenance: original. Related work: arXiv:2612.18859 §2; OP-4471

For all natural numbers m, L, K, and h, the profile tradeoff scale ordinal_ef1_profile_scale m L K h is greater than or equal to 0.
-/

/-- The two-ranking recourse scale function B_L(K,h) is always nonnegative. -/
theorem ordinal_ef1_profile_scale_nonneg (m L K h : ℕ) :
    0 ≤ ordinal_ef1_profile_scale m L K h := by
  simp [ordinal_ef1_profile_scale]
  positivity
