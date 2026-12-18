import AFTD.Prelude
import AFTD.Kb.Tcs.NonzeroSquareMomentGap

/-!
# square_weight_rank_one_moment_column

Topic: information   Node: 50f524c704a8

Provenance: helper lemma. arXiv:2611.30048 Conjecture 2 (OP-2246)

Over a field F of order 2d+3 with everywhere nonzero multipliers v, let a be a sequence in F such that a(i)a(j) plus the sum over x in F of v(x)^2 x^(i+j) is zero for 0 ≤ i,j ≤ d. Then there exists t in F with a(i) = a(0)t^i throughout 0 ≤ i ≤ d.
-/

theorem square_weight_rank_one_moment_column
    {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hq : Fintype.card F = 2*d+3) (v : F → F) (hv : ∀ x, v x ≠ 0)
    (a : ℕ → F)
    (h : ∀ i ≤ d, ∀ j ≤ d, a i * a j + ∑ x : F, v x ^ 2 * x ^ (i+j) = 0) :
    ∃ t : F, ∀ i ≤ d, a i = a 0 * t^i := by
  have he (i j r s : ℕ) (hi : i ≤ d) (hj : j ≤ d) (hr : r ≤ d) (hs : s ≤ d)
      (heq : i+j = r+s) : a i * a j = a r * a s := by
    have hij := h i hi j hj
    rw [heq] at hij
    exact add_right_cancel (hij.trans (h r hr s hs).symm)
  by_cases h0 : a 0 = 0
  · have hz (i : ℕ) (hi : i < d) : a i = 0 := by
      induction i with
      | zero => exact h0
      | succ i ih =>
        have hh := he (i+1) (i+1) i (i+2) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        rw [ih (by omega), zero_mul] at hh
        exact mul_self_eq_zero.mp hh
    have hm (i : ℕ) (hi : i < 2*d) : ∑ x : F, v x ^ 2 * x ^ i = 0 := by
      have hh := h (i/2) (by omega) (i-i/2) (by omega)
      rw [hz _ (by omega), zero_mul, zero_add, show i/2 + (i-i/2) = i by omega] at hh
      exact hh
    have hh := h d le_rfl d le_rfl
    rw [← two_mul, nonzero_square_moment_gap hq v hv hm, add_zero] at hh
    refine ⟨0, fun i hi => ?_⟩
    rw [h0, zero_mul]
    rcases hi.eq_or_lt with rfl | hl
    · exact mul_self_eq_zero.mp hh
    · exact hz i hl
  · refine ⟨a 1 / a 0, ?_⟩
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := he (i+1) 0 i 1 hi (by omega) (by omega) (by omega) (by omega)
      rw [pow_succ, ← mul_assoc, ← ih (by omega), ← mul_div_assoc, eq_div_iff h0]
      exact hh
