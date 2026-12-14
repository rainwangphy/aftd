import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindUniformContentionShortfallLeHalfAdd
import AFTD.Kb.Tcs.PriorAwareUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue

/-!
# prior_aware_contention_gap_le_inv_sqrt_capacity

Topic: online_algorithms   Node: 8d9871427ef6

Provenance: helper lemma. step towards offline_contention_prior_gap_mod_four_zero_or_three

For every independence order t ≥ 3, the excess A_t(k) − B_t(k) of the prior-aware over the prior-blind uniform contention value is eventually at most k^(-1/2): the price of knowing the activation law is O(k^(-1/2)). This is the best order reachable from the currently proved bounds (the target k^(-3/2) refinement is open).
-/

open Filter in
/-- The price of the prior is at most k^(-1/2) eventually: A_t(k) − B_t(k) ≤ k^{-1/2} for all t ≥ 3, combining A_t ≤ 1 with the proved shortfall bound √k (1 − B_t) ≤ 1/2 + 1/√k. -/
theorem prior_aware_contention_gap_le_inv_sqrt_capacity (t : ℕ) (ht : 3 ≤ t) :
    ∀ᶠ k : ℕ in atTop,
      prior_aware_uniform_contention_value t k - prior_blind_uniform_contention_value t k ≤
        (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 4] with k hk
  have hA : prior_aware_uniform_contention_value t k ≤ 1 := by
    unfold prior_aware_uniform_contention_value
    by_cases hne : ({c : ℝ | c ∈ Set.Icc 0 1 ∧
      ∀ (n : ℕ), k ≤ n → ∀ x : Fin n → ℝ,
      (∀ i, x i ∈ Set.Icc 0 1) → (∑ i, x i) ≤ k →
      ∀ μ : Finset (Fin n) → ℝ, (∀ R, 0 ≤ μ R) → (∑ R, μ R) = 1 →
        (∀ J : Finset (Fin n), J.card ≤ max 1 t →
          (∑ R ∈ Finset.univ.filter (fun R => J ⊆ R), μ R) = ∏ j ∈ J, x j) →
        ∃ σ : Finset (Fin n) → Finset (Fin n) → ℝ,
          (∀ R S, 0 ≤ σ R S) ∧ (∀ R, (∑ S, σ R S) = 1) ∧
          (∀ R S, ¬(S ⊆ R ∧ S.card ≤ k) → σ R S = 0) ∧
          ∀ i : Fin n, 0 < x i → c * x i ≤
            ∑ R : Finset (Fin n), μ R * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), σ R S)}).Nonempty
    · exact csSup_le hne (fun c hc => hc.1.2)
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]; simp
  have h := prior_blind_uniform_contention_shortfall_le_half_add t k ht (by omega)
  have hkR : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hs2 : (2:ℝ) ≤ Real.sqrt k := by
    rw [show (2:ℝ) = Real.sqrt 4 by
      rw [show (4:ℝ) = 2^2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hkR
  have hpow : (k : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt k := by
    rw [Real.rpow_neg (by linarith), Real.sqrt_eq_rpow]; simp
  rw [hpow]
  have hs : 0 < Real.sqrt (k:ℝ) := by linarith
  rw [le_div_iff₀ hs]
  have h1 : 1 / Real.sqrt (k:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hs]; linarith
  nlinarith
