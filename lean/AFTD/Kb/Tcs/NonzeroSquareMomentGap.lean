import AFTD.Prelude

/-!
# nonzero_square_moment_gap

Topic: information   Node: 5ddb31a4c5bb

Provenance: helper lemma. arXiv:2611.30048 Conjecture 2 (OP-2246)

Let F be a finite field of cardinality 2d+3 with d a natural number. Suppose v is a nowhere zero function from F to F. If the sums of v(x)^2 x^i over F vanish for every natural i less than 2d, the sum also vanishes at i = 2d.
-/

open Finset Polynomial

theorem nonzero_square_moment_gap
    {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hq : Fintype.card F = 2*d+3) (v : F → F)
    (hv : ∀ x, v x ≠ 0) (hm : ∀ i < 2*d, ∑ x : F, v x ^ 2 * x ^ i = 0) :
    ∑ x : F, v x ^ 2 * x ^ (2*d) = 0 := by
  classical
  let M := fun i : ℕ => ∑ x : F, v x ^ 2 * x ^ i
  let p : F[X] := C (v 0 ^ 2) - C (M (2*d+1)) * X - C (M (2*d)) * X ^ 2
  have geom (a : F) (ha : a ≠ 0) (x : F) :
      (∑ i ∈ range (2*d+2), (x * a⁻¹) ^ i) =
        (if x = 0 then 1 else 0) - (if x = a then 1 else 0) := by
    by_cases hx : x = 0
    · subst x
      simp [Ne.symm ha, sum_range_succ']
    by_cases he : x = a
    · subst x
      rw [mul_inv_cancel₀ ha, if_neg ha, if_pos rfl]
      have hz : ((2*d+2 : ℕ) : F) + 1 = 0 := by
        rw [← Nat.cast_succ, show (2*d+2).succ = Fintype.card F by omega]
        exact FiniteField.cast_card_eq_zero F
      simpa only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] using
        (eq_sub_of_add_eq hz)
    rw [if_neg hx, if_neg he, sub_zero]
    have hne : x * a⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (by
      rw [← div_eq_mul_inv, Ne, div_eq_one_iff_eq ha]
      exact he)
    refine (mul_eq_zero.mp ?_).resolve_right hne
    rw [geom_sum_mul, show 2*d+2 = Fintype.card F - 1 by omega,
      FiniteField.pow_card_sub_one_eq_one _ (mul_ne_zero hx (inv_ne_zero ha)), sub_self]
  have heval (a : F) : p.eval a = v a ^ 2 := by
    simp only [p, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
    by_cases ha : a = 0
    · simp [ha]
    have h :
        (∑ i ∈ range (2*d+2), M i * (a⁻¹)^i) = v 0 ^ 2 - v a ^ 2 := by
      calc
        _ = ∑ x : F, v x ^ 2 * (∑ i ∈ range (2*d+2), (x*a⁻¹)^i) := by
          simp only [M, sum_mul, mul_pow, mul_assoc, mul_sum]
          rw [sum_comm]
        _ = _ := by simp [geom a ha, mul_sub, sum_sub_distrib]
    have hz : ∑ i ∈ range (2*d), M i * (a⁻¹)^i = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [M, hm i (mem_range.mp hi)]
    rw [sum_range_succ, sum_range_succ, hz, zero_add] at h
    have hp : (a⁻¹)^(2*d+2) = 1 := by
      rw [show 2*d+2 = Fintype.card F - 1 by omega]
      exact FiniteField.pow_card_sub_one_eq_one _ (inv_ne_zero ha)
    have h1 : (a⁻¹)^(2*d+1) = a := by
      apply mul_right_cancel₀ (inv_ne_zero ha)
      rw [← pow_succ, hp, mul_inv_cancel₀ ha]
    have h2 : (a⁻¹)^(2*d) = a ^ 2 := by
      apply mul_right_cancel₀ (inv_ne_zero ha)
      rw [← pow_succ, h1, sq, mul_assoc, mul_inv_cancel₀ ha, mul_one]
    rw [h1, h2] at h
    linear_combination -h
  by_contra hne
  have hd : p.natDegree = 2 := by
    unfold p
    rw [natDegree_sub_eq_right_of_natDegree_lt]
    · exact natDegree_C_mul_X_pow _ _ (show M (2*d) ≠ 0 from hne)
    · rw [natDegree_C_mul_X_pow _ _ (show M (2*d) ≠ 0 from hne)]
      have hb := natDegree_sub_le (C (v 0 ^ 2)) (C (M (2*d+1)) * X)
      have hc : (C (M (2*d+1)) * X).natDegree ≤ (C (M (2*d+1))).natDegree + (X : F[X]).natDegree := natDegree_mul_le
      simp only [natDegree_C, natDegree_X] at hb hc
      omega
  have hpow : p^(d+1) = 1 := by
    apply eq_of_natDegree_lt_card_of_eval_eq (f := id) _ _ Function.injective_id
    · intro x
      rw [id_eq, eval_pow, heval, ← pow_mul, eval_one,
        show 2*(d+1) = Fintype.card F - 1 by omega]
      exact FiniteField.pow_card_sub_one_eq_one _ (hv x)
    · rw [natDegree_pow, hd, natDegree_one, hq]
      omega
  have hbad := congrArg natDegree hpow
  rw [natDegree_pow, hd, natDegree_one] at hbad
  omega
