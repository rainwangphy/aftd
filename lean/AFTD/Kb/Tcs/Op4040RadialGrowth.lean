import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583RadialRecOde
import AFTD.Kb.Tcs.Op3583PositiveTransport
import AFTD.Kb.Tcs.Op4040RadialSquareFactorization
import AFTD.Kb.Tcs.Op3583RadialTermPos

/-!
# op4040_radial_growth

Topic: combinatorics   Node: f1e5f1d8a33c

Provenance: helper lemma. OP-4040. IN-2547. Radial coefficient matrices, retaining the weighted endpoint. Experiments 70870, 70919, 73075 and 73090.

The positive radial polynomial of index j below p is increasing on the ray from one and divided by the j-th power of its argument is decreasing, both weakly.
-/

open Finset

theorem op4040_radial_growth {d : ℝ} (hd : 2 ≤ d) {p j : ℕ} (hj : j < p)
    {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    op3583_radial_term d p j s ≤ op3583_radial_term d p j t ∧
    op3583_radial_term d p j t * s^j ≤ op3583_radial_term d p j s * t^j := by
  obtain ⟨c,hc,f⟩ := op4040_radial_square_factorization hd hj.le
  have a := op3583_radial_term_pos hd hj.le hs
  have b := op3583_radial_term_pos hd hj.le (hs.trans hst)
  have sp : 0 ≤ s := by linarith
  have tp : 0 ≤ t := sp.trans hst
  have st : s^2 ≤ t^2 := by gcongr
  constructor
  · apply le_of_sq_le_sq _ b.le
    rw [f,f]
    refine prod_le_prod (fun i _ => add_nonneg (sq_nonneg _) (hc i)) fun i _ => ?_
    exact add_le_add_left st _
  · apply le_of_sq_le_sq _ (mul_nonneg a.le (pow_nonneg tp _))
    rw [mul_pow,mul_pow,f,f,←pow_mul,←pow_mul,mul_comm j 2,pow_mul,pow_mul]
    rw [show (s^2)^j=∏ _i : Fin j, s^2 by simp,show (t^2)^j=∏ _i : Fin j, t^2 by simp,
      ← prod_mul_distrib,← prod_mul_distrib]
    refine prod_le_prod (fun i _ => mul_nonneg (add_nonneg (sq_nonneg _) (hc i)) (sq_nonneg _))
      fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left st (hc i)]
