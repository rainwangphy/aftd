import AFTD.Prelude

/-!
# hypermetric_pointwise_failure

Topic: combinatorics   Node: d4de40d736c7

Provenance: original. Related work: OP-4383, arXiv:2612.38194, Section 4. Obstruction to bounding the conjectured product by a nonnegative Gaussian integrand at each scale.

There exist real functions a,b,q on Fin 2 with a₀≠a₁, both qⱼ>0, and t>0 such that exp(−t(a₀−a₁)²) + exp(−t((b₀−b₁)²+q₀+q₁)) + ∑ⱼ exp(−tqⱼ) is strictly less than ∑ᵢ∑ⱼ exp(−t((aᵢ−bⱼ)²+qⱼ)).
-/

theorem hypermetric_pointwise_failure :
    ∃ a b : Fin 2 → ℝ, ∃ q : Fin 2 → ℝ, ∃ t : ℝ,
      a 0 ≠ a 1 ∧ (∀ i, 0 < q i) ∧ 0 < t ∧
      Real.exp (-t * (a 0 - a 1)^2) +
      Real.exp (-t * ((b 0 - b 1)^2 + q 0 + q 1)) +
      (∑ j, Real.exp (-t * q j)) <
      ∑ i, ∑ j, Real.exp (-t * ((a i - b j)^2 + q j)) := by
  let t := Real.log (5/4)
  have ep (n : ℕ) : Real.exp (-t * n) = ((4:ℝ)/5)^n := by
    rw [mul_comm,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<5/4)]
    norm_num
  refine ⟨![-1,1], ![0,0], ![1,6], t, by norm_num, ?_, Real.log_pos (by norm_num), ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := ep 1
    have h2 := ep 2
    have h4 := ep 4
    have h6 := ep 6
    have h7 := ep 7
    norm_num at h1 h2 h4 h6 h7 ⊢
    linarith only [h1,h2,h4,h6,h7]
