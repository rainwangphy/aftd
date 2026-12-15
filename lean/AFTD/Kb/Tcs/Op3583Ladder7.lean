import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Shift7Rec
import AFTD.Kb.Tcs.Op3583Shift7Nonneg
import AFTD.Kb.Tcs.Op3583AngularLadder
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583Shift7

/-!
# op3583_ladder7

Topic: combinatorics   Node: 73c5e4af9f47

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

In dimension d ≥ 2 the explicit sequence gives an angular ladder of degree 7 for D equal to d(d+1)(d+2)/3.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_ladder7 (d : ℝ) (hd : 2 ≤ d) (D : ℕ) (hD : (D:ℝ) = d*(d+1)*(d+2)/3) :
    op3583_angular_ladder d 7 D := by
  have hp : 0 < d := by linarith
  let c : ℕ → ℝ := fun i => if i = 0 then (d*(d+2)/(6*(d+1)))*(18 + 12*(d-2) + 2*(d-2)^2) else if i = 1 then (d*(d+2)/(6*(d+1)))*(-189 - 102*(d-2) - 13*(d-2)^2) else if i = 2 then (d*(d+2)/(6*(d+1)))*(756 + 336*(d-2) + 36*(d-2)^2) else if i = 3 then (d*(d+2)/(6*(d+1)))*(-1485 - 576*(d-2) - 55*(d-2)^2) else if i = 4 then (d*(d+2)/(6*(d+1)))*(1584 + 564*(d-2) + 50*(d-2)^2) else if i = 5 then (d*(d+2)/(6*(d+1)))*(-936 - 318*(d-2) - 27*(d-2)^2) else if i = 6 then (d*(d+2)/(6*(d+1)))*(288 + 96*(d-2) + 8*(d-2)^2) else if i = 7 then (d*(d+2)/(6*(d+1)))*(-36 - 12*(d-2) - (d-2)^2) else 0
  refine ⟨op3583_shift7 d,c,?_,?_,?_,op3583_shift7_nonneg d hd,?_⟩
  · intro u
    norm_num [op3583_shift7,c,sum_range_succ,smul_eq_mul]
    ring
  · rw [hD]
    norm_num [op3583_shift7,smul_eq_mul]
    field_simp
    ring
  · intro k hk z A hA
    push_cast
    exact op3583_shift7_rec d hd k hk z A hA
  · norm_num [op3583_shift7,smul_eq_mul,prod_range_succ]
    ring
