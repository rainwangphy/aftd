import AFTD.Prelude

/-!
# op4040_two_block_tail

Topic: combinatorics   Node: 137d359bbb8b

Provenance: helper lemma. OP-4040. IN-2547. Radial coefficient matrices, retaining the weighted endpoint. Experiments 70870, 70919, 73075 and 73090.

A two-block matrix with diagonal blocks constant f and cross blocks constant c has nonpositive quadratic form whenever |c| ≤ -f.
-/

open Finset

theorem op4040_two_block_tail {N : ℕ} (side : Fin N → Bool) (u : Fin N → ℝ)
    (f c : ℝ) (hc : |c| ≤ -f) :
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

  obtain ⟨l,r⟩ := abs_le.mp hc
  have H := mul_nonpos_of_nonpos_of_nonneg (show f+c ≤ 0 by linarith) (sq_nonneg (X+Y))
  have K := mul_nonpos_of_nonpos_of_nonneg (show f-c ≤ 0 by linarith) (sq_nonneg (X-Y))
  linarith only [H,K]
