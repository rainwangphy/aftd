import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Angle
import AFTD.Kb.Tcs.Op3583Radial

/-!
# op3583_distance_seven_expansion

Topic: combinatorics   Node: 1f2ae452df04

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

The seventh power of t−u is the indicated degree-zero term plus a linear combination of the seven products of radial and angular factors.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_distance_seven_expansion (t u : ℝ) :
    let b : Fin 7 → ℝ := ![-7/448,49/6720,-49/11648,3/128,-189/23040,21/640,-3/640]
    (t-u)^7 = t^7+21*t^5/8+21*t^3/16+7*t/64 +
      ∑ l, b l * (op3583_radial l t * op3583_angle l u) := by
  norm_num [Fin.sum_univ_succ,op3583_angle,op3583_radial]
  ring
