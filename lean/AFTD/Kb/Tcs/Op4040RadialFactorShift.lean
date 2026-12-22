import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op4040RadialSquareFactorization

/-!
# op4040_radial_factor_shift

Topic: combinatorics   Node: afd31ef56dc2

Provenance: helper lemma. OP-4040. IN-2547. Mixed midpoint approach. This step connects the all-degree radial moment polynomials to the scalar derivative test. See experiments 73124 and 73151.

Given a quadratic factorization of the squared radial polynomial and t²=1+1/h for h positive, its reciprocal square is the product of h/(1+(1+c_i)h) with the same constants.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
open Real Filter Topology

theorem op4040_radial_factor_shift {d : ℝ} {p j : ℕ} (c : Fin j → ℝ)
    (hs : ∀ t : ℝ, op3583_radial_term d p j t ^ 2 = ∏ i, (t^2+c i))
    (t h : ℝ) (ht : t^2 = 1+h⁻¹) (hh : 0 < h) :
    (op3583_radial_term d p j t ^ 2)⁻¹ = ∏ i, h/(1+(1+c i)*h) := by
  rw [hs, ←Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ht, show 1+(1+c i)*h = (1+h⁻¹+c i)*h by field_simp; ring]
  rw [div_mul_eq_div_div_swap,div_self hh.ne',one_div]
