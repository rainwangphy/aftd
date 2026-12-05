import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindUniformContentionShortfallLeHalfAdd
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePartOne
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue

/-!
# prior_blind_uniform_contention_shortfall_upper_asymptotic_first_plateau

Topic: online_algorithms   Node: 87b40759e2ad

Provenance: helper lemma. step towards prior_blind_uniform_contention_four_order_plateaus

For every independence order t with 3 ≤ t ≤ 6 and every ε > 0, eventually in the capacity k, sqrt(k) times one minus the prior-blind uniform contention value at (t,k) is at most one half plus ε.
-/

-- none

/-- The upper half of the plateau asymptotic for 3 ≤ t ≤ 6: the shortfall is eventually at most 1/2 + ε, matching `even_normal_quadrature_positive_part ((t+1)/4) = 1/2` for these t. -/
theorem prior_blind_uniform_contention_shortfall_upper_asymptotic_first_plateau
    (t : ℕ) (ht : 3 ≤ t) (ht6 : t ≤ 6) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      Real.sqrt (k : ℝ) * (1 - prior_blind_uniform_contention_value t k) ≤ 1 / 2 + ε := by
  have hlim : Filter.Tendsto (fun k : ℕ => (Real.sqrt (k:ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (gt_mem_nhds hε), Filter.eventually_ge_atTop 1] with k hk hk1
  have h := prior_blind_uniform_contention_shortfall_le_half_add t k ht hk1
  have e : 1 / Real.sqrt (k:ℝ) = (Real.sqrt (k:ℝ))⁻¹ := one_div _
  rw [e] at h
  linarith
