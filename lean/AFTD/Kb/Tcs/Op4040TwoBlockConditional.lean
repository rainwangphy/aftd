import AFTD.Prelude

/-!
# op4040_two_block_conditional

Topic: combinatorics   Node: fe86ec5523ae

Provenance: helper lemma. OP-4040. IN-2547. Radial coefficient matrices, retaining the weighted endpoint. Experiments 70870, 70919, 73075 and 73090.

For two groups, a matrix with within-group coefficient f and cross coefficient c has nonpositive quadratic form on vectors perpendicular to the vector of positive group values a,b provided f(a²+b²) ≤ 2cab.
-/

open Finset

theorem op4040_two_block_conditional {N : ℕ} (side : Fin N → Bool) (u : Fin N → ℝ)
    (a b f c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : (∑ i, u i * (if side i then a else b)) = 0)
    (hcost : f*(a^2+b^2) ≤ 2*c*a*b) :
    (∑ i, ∑ j, u i*u j*(if side i = side j then f else c)) ≤ 0 := by
  let X := ∑ i, if side i then u i else 0
  let Y := ∑ i, if side i then 0 else u i
  have form : (∑ i, ∑ j, u i*u j*(if side i = side j then f else c)) =
      f*(X*X+Y*Y)+c*(X*Y+Y*X) := by
    unfold X Y
    simp only [mul_add, sum_mul_sum]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    cases e : side i <;> cases t : side j <;> simp [e,t] <;> ring
  rw [form]

  have h0 : X*a+Y*b = 0 := by
    refine Eq.trans ?_ h
    simp only [X,Y,sum_mul,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases e : side i <;> simp [e]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
  rw [mul_zero]
  calc
    _ = (f*(a^2+b^2)-2*c*a*b)*X^2 := by
      linear_combination (f*(Y*b-X*a)+2*c*X*b)*h0
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcost) (sq_nonneg _)
