import AFTD.Prelude

/-!
# op3954_quadratic_leverage_card_bound

Topic: combinatorics   Node: df5c0805423f

Provenance: helper lemma. knowledgebase, OP-3954

Given d ≥ 2, N ≥ 1, a positive real R > 0, and nonzero vectors a : Fin N → EuclideanSpace ℝ (Fin d), write b(i) = ‖a(i)‖² * (R² + ‖a(i)‖²) and h(i) = (d : ℝ) * b(i) / ∑ j, b(j). If h(i) ≥ 2/5 for all i, then 2 * N ≤ 5 * d.
-/

/-- If every quadratic leverage h_i is at least 2/5, then the total number of points N satisfies 2N <= 5d. -/
theorem op3954_quadratic_leverage_card_bound (d N : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N) (R : ℝ) (hR : 0 < R)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (ha : ∀ i, a i ≠ 0)
    (h_ge : let b : Fin N → ℝ := fun i => ‖a i‖ ^ 2 * (R ^ 2 + ‖a i‖ ^ 2)
            let h : Fin N → ℝ := fun i => (d : ℝ) * b i / ∑ j, b j
            ∀ i, 2 / 5 ≤ h i) :
    2 * N ≤ 5 * d := by
  let b : Fin N → ℝ := fun i => ‖a i‖ ^ 2 * (R ^ 2 + ‖a i‖ ^ 2)
  have hb : ∀ i, 0 < b i := by
    intro i
    have hnorm : 0 < ‖a i‖ := norm_pos_iff.mpr (ha i)
    have hsq : 0 < ‖a i‖ ^ 2 := by positivity
    have hR2 : 0 < R ^ 2 := by positivity
    have : 0 < R ^ 2 + ‖a i‖ ^ 2 := add_pos hR2 hsq
    exact mul_pos hsq this
  have hBpos : 0 < ∑ j, b j := by
    refine Finset.sum_pos (fun j _ => hb j) ?_
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h_ge' : ∀ i, (2 / 5 : ℝ) ≤ (d : ℝ) * b i / ∑ j, b j := by
    simpa only [b] using h_ge
  have hsum : ∑ i : Fin N, (2 / 5 : ℝ) ≤ ∑ i : Fin N, (d : ℝ) * b i / ∑ j, b j := by
    exact Finset.sum_le_sum (fun i _ => h_ge' i)
  have hLHS : ∑ i : Fin N, (2 / 5 : ℝ) = (N : ℝ) * (2 / 5) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hRHS : ∑ i : Fin N, (d : ℝ) * b i / ∑ j, b j = (d : ℝ) := by
    rw [← Finset.sum_div]
    have hmul : ∑ i : Fin N, (d : ℝ) * b i = (d : ℝ) * ∑ i : Fin N, b i := by
      rw [Finset.mul_sum]
    rw [hmul]
    have hBne : (∑ j, b j) ≠ 0 := ne_of_gt hBpos
    exact mul_div_cancel_right₀ (d : ℝ) hBne
  rw [hLHS, hRHS] at hsum
  have hreal : (2 / 5 : ℝ) * (N : ℝ) ≤ (d : ℝ) := by linarith
  have hcast : ((2 * N : ℕ) : ℝ) ≤ ((5 * d : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hcast
