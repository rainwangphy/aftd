import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Angle

/-!
# op3583_angle_square

Topic: combinatorics   Node: bb86fb40caf8

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

Adding the constant one to the seven zonal terms gives (640/3)(1+u)u²(u²−1/4)².
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_angle_square (u : ℝ) :
    1 + ∑ l, op3583_angle l u = 640/3*(1+u)*u^2*(u^2-1/4)^2 := by
  norm_num [op3583_angle,Fin.sum_univ_succ]
  ring
