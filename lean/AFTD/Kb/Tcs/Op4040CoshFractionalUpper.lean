import AFTD.Prelude

/-!
# op4040_cosh_fractional_upper

Topic: combinatorics   Node: 53bc68f55974

Provenance: helper lemma. OP-4040. IN-2547. Radial coefficient matrices, retaining the weighted endpoint. Experiments 70870, 70919, 73075 and 73090.

For b between zero and one, cosh(bx) is at most the b-th power of cosh x.
-/

open Finset

theorem op4040_cosh_fractional_upper (b x : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.cosh (b*x) ≤ (Real.cosh x) ^ b := by
  have e := (Real.concaveOn_rpow hb hb1).2
    (show Real.exp x ∈ Set.Ici (0:ℝ) from (Real.exp_pos x).le)
    (show Real.exp (-x) ∈ Set.Ici (0:ℝ) from (Real.exp_pos (-x)).le)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at e
  rw [Real.cosh_eq,Real.cosh_eq,show b*x=x*b by ring,←neg_mul,Real.exp_mul,Real.exp_mul]
  rw [show (Real.exp x + Real.exp (-x))/2 = 1/2 * Real.exp x + 1/2 * Real.exp (-x) by ring]
  linarith only [e]
