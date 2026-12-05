import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindContentionThreeWiseFiniteGuarantee
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue

/-!
# prior_blind_uniform_contention_shortfall_le_half_add

Topic: online_algorithms   Node: c4fe977b66ee

Provenance: helper lemma. step towards prior_blind_uniform_contention_four_order_plateaus

For every independence order t at least 3 and every capacity k at least one, sqrt(k) times the shortfall one minus the prior-blind uniform contention value is at most one half plus one over sqrt(k).
-/

-- none

/-- Normalized shortfall bound: `sqrt k * (1 - c_t k) ≤ 1/2 + 1/sqrt k`, read off from the existing guarantee `c_t k ≥ 1 - (sqrt k/2 + 1)/k`. -/
theorem prior_blind_uniform_contention_shortfall_le_half_add (t k : ℕ) (ht : 3 ≤ t) (hk : 1 ≤ k) :
    Real.sqrt (k : ℝ) * (1 - prior_blind_uniform_contention_value t k) ≤
      1 / 2 + 1 / Real.sqrt (k : ℝ) := by
  have h := prior_blind_contention_three_wise_finite_guarantee t k ht hk
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hs : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.2 hkR
  have hsq : Real.sqrt (k:ℝ) ^ 2 = (k:ℝ) := Real.sq_sqrt hkR.le
  generalize Real.sqrt (k:ℝ) = s at h hs hsq ⊢
  rw [← hsq] at h
  have h1 : 1 - prior_blind_uniform_contention_value t k ≤ (s/2+1)/s^2 := by linarith
  calc s * (1 - prior_blind_uniform_contention_value t k) ≤ s * ((s/2+1)/s^2) :=
        mul_le_mul_of_nonneg_left h1 hs.le
    _ = 1/2 + 1/s := by
        have := hs.ne'
        field_simp
