import AFTD.Prelude

/-!
# asymp_ratio_lower_bound_of_linear_bound

Topic: online_algorithms   Node: 9d42165cc22b

Provenance: helper lemma. arXiv:2612.41520, proof of Corollary 1.2

For any real numbers ρ and β, if (((8 * ω + 1) / 5 : ℕ) : ℝ) ≤ ρ * (ω : ℝ) + β for every natural number ω ≥ 1 (where division is integer division on ℕ), then 8 / 5 ≤ ρ.
-/

/-- Lower bound on asymptotic slope: if floor((8w+1)/5) <= rho * w + beta for all w >= 1, then 8/5 <= rho. -/
theorem asymp_ratio_lower_bound_of_linear_bound
    (ρ β : ℝ)
    (h : ∀ ω : ℕ, 1 ≤ ω → (((8 * ω + 1) / 5 : ℕ) : ℝ) ≤ ρ * (ω : ℝ) + β) :
    8 / 5 ≤ ρ := by
  by_contra! hlt
  have hpos : 0 < 8 - 5 * ρ := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (β / (8 - 5 * ρ))
  have hk : 1 ≤ 5 * (n + 1) := by omega
  have hk_eval := h (5 * (n + 1)) hk
  have hdiv : (8 * (5 * (n + 1)) + 1) / 5 = 8 * (n + 1) := by omega
  rw [hdiv] at hk_eval
  push_cast at hk_eval
  have hlt_k : β / (8 - 5 * ρ) < ((n : ℝ) + 1) := by linarith
  have hmul : β < ((n : ℝ) + 1) * (8 - 5 * ρ) := (div_lt_iff₀ hpos).mp hlt_k
  nlinarith
