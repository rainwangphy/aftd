import AFTD.Prelude

/-!
# half_bundle_price_pad

Topic: fair_division   Node: 1cdfde0e0416

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

Given nonnegative prices and a fractional matching between finite sets with row sums at most one and column sums at most two thirds, add a dummy row per row and two per column, two dummy columns per column and three per row. One can give dummy edges zero price and construct a nonnegative matrix with exact row and column sums three and two, earning three times the original revenue.
-/

open Finset
set_option maxHeartbeats 1200000

theorem half_bundle_price_pad
    {I G : Type} [Fintype I] [Fintype G] (f x : I → G → ℝ)
    (hf : ∀ i e, 0 ≤ f i e) (hx : ∀ i e, 0 ≤ x i e)
    (hr : ∀ i, (∑ e, x i e) ≤ 1) (hc : ∀ e, (∑ i, x i e) ≤ 2/3) :
    ∃ F X : (I ⊕ I ⊕ (G × Fin 2)) → (G ⊕ (G × Fin 2) ⊕ (I × Fin 3)) → ℝ,
      (∀ a b, 0 ≤ F a b) ∧ (∀ a b, 0 ≤ X a b) ∧
      (∀ a, (∑ b, X a b) = 3) ∧ (∀ b, (∑ a, X a b) = 2) ∧
      3 * (∑ i, ∑ e, x i e * f i e) = (∑ a, ∑ b, X a b * F a b) ∧
      (∀ i e, F (.inl i) (.inl e) = f i e) ∧
      (∀ a b, F (.inr a) b = 0) ∧ (∀ a b, F a (.inr b) = 0) := by
  classical
  let F : (I ⊕ I ⊕ (G × Fin 2)) → (G ⊕ (G × Fin 2) ⊕ (I × Fin 3)) → ℝ :=
    fun a b => match a, b with
    | .inl i, .inl e => f i e
    | _, _ => 0
  let X : (I ⊕ I ⊕ (G × Fin 2)) → (G ⊕ (G × Fin 2) ⊕ (I × Fin 3)) → ℝ :=
    fun a b => match a, b with
    | .inl i, .inl e => 3 * x i e
    | .inl i, .inr (.inl _) => 0
    | .inl i, .inr (.inr t) => if i = t.1 then 1 - (∑ e, x i e) else 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl _), .inr (.inl _) => 0
    | .inr (.inl i), .inr (.inr t) => if i = t.1 then 1 else 0
    | .inr (.inr s), .inl e =>
        if s.1 = e then 1 - (3/2) * (∑ i, x i e) else 0
    | .inr (.inr s), .inr (.inl t) => if s.1 = t.1 then 1 else 0
    | .inr (.inr s), .inr (.inr t) => (1/2) * x t.1 s.1
  refine ⟨F,X,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (i|a) (e|b) <;> simp [F,hf]
  · have hrow (i) : 0 ≤ 1 - (∑ e, x i e) := sub_nonneg.mpr (hr i)
    have hcol (e) : 0 ≤ 1 - (3/2) * (∑ i, x i e) := by linarith only [hc e]
    rintro (i|(j|s)) (e|(u|t)) <;> simp only [X] <;>
      first
      | exact le_rfl
      | exact mul_nonneg (by norm_num) (hx _ _)
      | split <;> first | exact le_rfl | exact zero_le_one | exact hrow _ | exact hcol _
  · rintro (i|(j|s)) <;>
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three, X, sum_add_distrib] <;>
      simp [← mul_sum] <;> ring
  · rintro (e|(u|t)) <;>
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_three, X, sum_add_distrib] <;>
      simp [← mul_sum] <;> ring
  · simp [Fintype.sum_sum_type, F, X, mul_sum, ← mul_assoc]
  · intro i e
    rfl
  · intro a b
    cases b <;> rfl
  · intro a b
    cases a <;> rfl
