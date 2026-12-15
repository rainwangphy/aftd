import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Shift6Rec
import AFTD.Kb.Tcs.Op3583Shift6Nonneg
import AFTD.Kb.Tcs.Op3583AngularLadder
import AFTD.Kb.Tcs.Op3583Shift6
import AFTD.Kb.Tcs.Op3583AngularAction

/-!
# op3583_ladder6

Topic: combinatorics   Node: 566b085f7bad

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

In dimension d ≥ 2 the explicit sequence gives an angular ladder of degree 6 for D equal to d(d+1)(d+5)/6.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_ladder6 (d : ℝ) (hd : 2 ≤ d) (D : ℕ) (hD : (D:ℝ) = d*(d+1)*(d+5)/6) :
    op3583_angular_ladder d 6 D := by
  have hp : 0 < d := by linarith
  let c : ℕ → ℝ := fun i => if i = 0 then (d/(6*(d+1)*(d+5)))*(441 + 420*(d-2) + 142*(d-2)^2 + 20*(d-2)^3 + (d-2)^4) else if i = 1 then (d/(6*(d+1)*(d+5)))*(-3528 - 3066*(d-2) - 954*(d-2)^2 - 126*(d-2)^3 - 6*(d-2)^4) else if i = 2 then (d/(6*(d+1)*(d+5)))*(10584 + 8610*(d-2) + 2547*(d-2)^2 + 324*(d-2)^3 + 15*(d-2)^4) else if i = 3 then (d/(6*(d+1)*(d+5)))*(-15120 - 11988*(d-2) - 3476*(d-2)^2 - 436*(d-2)^3 - 20*(d-2)^4) else if i = 4 then (d/(6*(d+1)*(d+5)))*(11088 + 8808*(d-2) + 2565*(d-2)^2 + 324*(d-2)^3 + 15*(d-2)^4) else if i = 5 then (d/(6*(d+1)*(d+5)))*(-4032 - 3264*(d-2) - 972*(d-2)^2 - 126*(d-2)^3 - 6*(d-2)^4) else if i = 6 then (d/(6*(d+1)*(d+5)))*(576 + 480*(d-2) + 148*(d-2)^2 + 20*(d-2)^3 + (d-2)^4) else 0
  refine ⟨op3583_shift6 d,c,?_,?_,?_,op3583_shift6_nonneg d hd,?_⟩
  · intro u
    norm_num [op3583_shift6,c,sum_range_succ,smul_eq_mul]
    ring
  · rw [hD]
    norm_num [op3583_shift6,smul_eq_mul]
    field_simp
    ring
  · intro k hk z A hA
    push_cast
    exact op3583_shift6_rec d hd k hk z A hA
  · norm_num [op3583_shift6,smul_eq_mul,prod_range_succ]
    ring
