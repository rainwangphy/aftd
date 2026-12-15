import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Shift7
import AFTD.Kb.Tcs.Op3583Shift72
import AFTD.Kb.Tcs.Op3583Shift73
import AFTD.Kb.Tcs.Op3583Shift74
import AFTD.Kb.Tcs.Op3583Shift75
import AFTD.Kb.Tcs.Op3583Shift76

/-!
# op3583_shift7_nonneg

Topic: combinatorics   Node: 0d04d03f81a8

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

Every member of the degree 7 angular sequence is nonnegative for d ≥ 2 and angular variable in [−1,1].
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_shift7_nonneg (d : ℝ) (hd : 2 ≤ d) (k : ℕ) (hk : k ≤ 7)
    (u : ℝ) (hu : |u| ≤ 1) : 0 ≤ op3583_shift7 d k u := by
  have hp : 0 < d := by linarith
  have hu' : 0 ≤ 1+u := by linarith [(abs_le.mp hu).1]
  have hn : 0 < d-1 := by linarith
  interval_cases k
  · refine (show 0 ≤ (d*(d+2)/(6*(d+1)))*((1+u)*u^2*((d+4)*u^2-3)^2) by positivity).trans_eq ?_
    norm_num [op3583_shift7,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show 0 ≤ d*(d+2)/(6*(d+1)) by positivity) (op3583_shift_7_6 d u hd hu)).trans_eq ?_
    norm_num [op3583_shift7,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show 0 ≤ d*(d+2)/(d+1) by positivity) (op3583_shift_7_5 d u hd hu)).trans_eq ?_
    norm_num [op3583_shift7,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show 0 ≤ 3*d*(d+2)/(d+1) by positivity) (op3583_shift_7_4 d u hd hu)).trans_eq ?_
    norm_num [op3583_shift7,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show 0 ≤ 24*d*(d+2)*(d+5) by positivity) (op3583_shift_7_3 d u hd hu)).trans_eq ?_
    norm_num [op3583_shift7,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show 0 ≤ 360*d*(d+2)*(d+3)*(d+4)*(d+5) by positivity) (op3583_shift_7_2 d u hd hu)).trans_eq ?_
    norm_num [op3583_shift7,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (show 0 ≤ (5040*d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5))*((1 + u)) by positivity).trans_eq ?_
    norm_num [op3583_shift7,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (show 0 ≤ (5040*d*(d-1)*(d+1)*(d+2)*(d+3)*(d+4)*(d+5))*((1)) by positivity).trans_eq ?_
    norm_num [op3583_shift7,Pi.smul_apply,smul_eq_mul]
