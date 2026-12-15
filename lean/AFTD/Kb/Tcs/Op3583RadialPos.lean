import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Radial

/-!
# op3583_radial_pos

Topic: combinatorics   Node: 4f90ab71cb02

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

Each of the seven radial polynomials is positive at every positive argument.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_radial_pos (l : Fin 7) {t : ℝ} (ht : 0 < t) :
    0 < op3583_radial l t := by
  fin_cases l <;> norm_num [op3583_radial] <;> positivity
