import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583SeventhRow
import AFTD.Kb.Tcs.Op3583AngleSquare
import AFTD.Kb.Tcs.Op3583RadialPos
import AFTD.Kb.Tcs.Op3583Angle
import AFTD.Kb.Tcs.Op3583Radial

/-!
# op3583_seventh_row_diagonal

Topic: combinatorics   Node: 0d6968b95758

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

At equal positive radii the row is r^14 times the nonnegative angular polynomial.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_seventh_row_diagonal (r u : ℝ) (hr : 0 < r) :
    op3583_seventh_row r r u = r^14 * (640/3*(1+u)*u^2*(u^2-1/4)^2) := by
  have ht : 0 < (r+r⁻¹)/2 := by positivity
  rw [← op3583_angle_square]
  unfold op3583_seventh_row
  simp only [fun l => div_self (op3583_radial_pos l ht).ne',one_mul]
  ring
