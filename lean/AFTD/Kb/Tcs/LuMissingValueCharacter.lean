import AFTD.Prelude

/-!
# lu_missing_value_character

Topic: graphs   Node: 4e004dc8f7d5

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Fourier cancellation for the coefficients of the trace of a cyclic transfer. Experiment 65011.

If a map on a nonempty finite set misses a value of a finite additive abelian group G, some nontrivial complex additive character has sum on the image, counted with multiplicity, of absolute value at least the size of the set divided by |G|. Use AddChar.sum_apply_eq_zero_iff_ne_zero on f x−a and sum over S. Remove the trivial character. Bound the remaining sum by triangle inequality and the largest summand using the cardinality of the dual in Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality.
-/

open Finset in
theorem lu_missing_value_character {G : Type} [AddCommGroup G] [Finite G]
    {α : Type} (S : Finset α) (f : α → G) (a : G) (nonempty : S.Nonempty) (miss : ∀ x ∈ S, f x ≠ a) :
    ∃ χ : AddChar G ℂ, χ ≠ 0 ∧
      (S.card:ℝ) ≤ (Nat.card G : ℝ) * ‖∑ x ∈ S, χ (f x)‖ := by
  classical
  cases nonempty_fintype G
  by_contra! h
  have h_sum_zero : (∑ χ : AddChar G ℂ, ∑ x ∈ S, χ (f x - a)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun x hx => ?_
    exact AddChar.sum_apply_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr (miss x hx))
  set T : Finset (AddChar G ℂ) := (univ : Finset (AddChar G ℂ)).erase 0
  have h_split : (∑ χ : AddChar G ℂ, ∑ x ∈ S, χ (f x - a)) =
      (S.card : ℂ) + ∑ χ ∈ T, ∑ x ∈ S, χ (f x - a) := by
    rw [← add_sum_erase (univ : Finset (AddChar G ℂ)) (fun χ => ∑ x ∈ S, χ (f x - a)) (mem_univ 0)]
    congr 1
    simp
  rw [h_split] at h_sum_zero
  have h_card_eq : (S.card : ℂ) = - ∑ χ ∈ T, ∑ x ∈ S, χ (f x - a) :=
    eq_neg_of_add_eq_zero_left h_sum_zero
  have h_norm : (S.card : ℝ) ≤ ∑ χ ∈ T, ‖∑ x ∈ S, χ (f x)‖ := by
    have h_norm1 : ‖(S.card : ℂ)‖ = (S.card : ℝ) := by simp
    rw [← h_norm1, h_card_eq, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    refine sum_le_sum fun χ hχ => ?_
    have h1 : (∑ x ∈ S, χ (f x - a)) = (∑ x ∈ S, χ (f x)) * χ (-a) := by
      simp_rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
      rw [← sum_mul]
    rw [h1, norm_mul, AddChar.norm_apply, mul_one]
  have hG : (0 : ℝ) ≤ (Nat.card G : ℝ) := by positivity
  have h1 : (Nat.card G : ℝ) * (S.card : ℝ) ≤ (Nat.card G : ℝ) * ∑ χ ∈ T, ‖∑ x ∈ S, χ (f x)‖ :=
    mul_le_mul_of_nonneg_left h_norm hG
  rw [mul_sum] at h1
  have h2 : ∑ χ ∈ T, (Nat.card G : ℝ) * ‖∑ x ∈ S, χ (f x)‖ ≤ ∑ χ ∈ T, (S.card : ℝ) :=
    sum_le_sum fun χ hχ => le_of_lt (h χ (mem_erase.mp hχ).1)
  rw [sum_const, nsmul_eq_mul] at h2
  have h3 : (Nat.card G : ℝ) * (S.card : ℝ) ≤ (T.card : ℝ) * (S.card : ℝ) := h1.trans h2
  have h5 : T.card < Nat.card G := by
    have h_card_T : T.card = Fintype.card (AddChar G ℂ) - 1 := by
      exact card_erase_of_mem (mem_univ 0)
    rw [h_card_T, AddChar.card_eq, Nat.card_eq_fintype_card]
    exact Nat.pred_lt Fintype.card_ne_zero
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr nonempty.card_pos
  have h4 : (Nat.card G : ℝ) ≤ (T.card : ℝ) := le_of_mul_le_mul_right h3 hS_pos
  have h5' : (T.card : ℝ) < (Nat.card G : ℝ) := Nat.cast_lt.mpr h5
  linarith
