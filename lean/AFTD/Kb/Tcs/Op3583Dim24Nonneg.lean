import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Dim24Sequence
import AFTD.Kb.Tcs.Op3583Dim24Shift1
import AFTD.Kb.Tcs.Op3583Dim24Shift2
import AFTD.Kb.Tcs.Op3583Dim24Shift3
import AFTD.Kb.Tcs.Op3583Dim24Shift4
import AFTD.Kb.Tcs.Op3583Dim24Shift5
import AFTD.Kb.Tcs.Op3583Dim24Shift6
import AFTD.Kb.Tcs.Op3583Dim24Shift7
import AFTD.Kb.Tcs.Op3583Dim24Shift8
import AFTD.Kb.Tcs.Op3583Dim24Shift9

/-!
# op3583_dim24_nonneg

Topic: combinatorics   Node: 3f020a99ce7e

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

All twelve angular functions for dimension 24 and order eleven are nonnegative on [−1,1].
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_dim24_nonneg (k : ℕ) (hk : k ≤ 11)
    (u : ℝ) (hu : |u| ≤ 1) : 0 ≤ op3583_dim24_sequence k u := by
  have hu' : 0 ≤ 1+u := by linarith [(abs_le.mp hu).1]
  interval_cases k
  · refine (show 0 ≤ (728/15)*((1+u)*u^2*(2*u-1)^2*(2*u+1)^2*(4*u-1)^2*(4*u+1)^2) by positivity).trans_eq ?_
    norm_num [op3583_dim24_sequence,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show (0:ℝ) ≤ (728/15) by norm_num) (op3583_dim24_shift1 u hu)).trans_eq ?_
    norm_num [op3583_dim24_sequence,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show (0:ℝ) ≤ (1456/3) by norm_num) (op3583_dim24_shift2 u hu)).trans_eq ?_
    norm_num [op3583_dim24_sequence,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show (0:ℝ) ≤ 4368 by norm_num) (op3583_dim24_shift3 u hu)).trans_eq ?_
    norm_num [op3583_dim24_sequence,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show (0:ℝ) ≤ 139776 by norm_num) (op3583_dim24_shift4 u hu)).trans_eq ?_
    norm_num [op3583_dim24_sequence,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show (0:ℝ) ≤ 698880 by norm_num) (op3583_dim24_shift5 u hu)).trans_eq ?_
    norm_num [op3583_dim24_sequence,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show (0:ℝ) ≤ 2490808320 by norm_num) (op3583_dim24_shift6 u hu)).trans_eq ?_
    norm_num [op3583_dim24_sequence,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show (0:ℝ) ≤ 2702527027200 by norm_num) (op3583_dim24_shift7 u hu)).trans_eq ?_
    norm_num [op3583_dim24_sequence,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show (0:ℝ) ≤ 12539725406208000 by norm_num) (op3583_dim24_shift8 u hu)).trans_eq ?_
    norm_num [op3583_dim24_sequence,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (mul_nonneg (show (0:ℝ) ≤ 24377226189668352000 by norm_num) (op3583_dim24_shift9 u hu)).trans_eq ?_
    norm_num [op3583_dim24_sequence,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (show 0 ≤ 13407474404317593600000*(1 + u) by positivity).trans_eq ?_
    norm_num [op3583_dim24_sequence,Pi.smul_apply,smul_eq_mul]
    ring
  · refine (show 0 ≤ (308371911299304652800000:ℝ)*(1) by positivity).trans_eq ?_
    norm_num [op3583_dim24_sequence,Pi.smul_apply,smul_eq_mul]
