import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Angle
import AFTD.Kb.Tcs.Op3583Radial

/-!
# op3583_seventh_row

Topic: combinatorics   Node: 6ed11d4da6f0

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

For positive radii r and s and angular inner product u, the row at s applied to r is the constant s^14 plus (rs)^7 times the sum of the seven angular terms multiplied by their radial ratios. The formula uses total real division.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

noncomputable def op3583_seventh_row (r s u : ℝ) : ℝ :=
  s^14 + (r*s)^7 * ∑ l,
    op3583_radial l ((r+r⁻¹)/2) / op3583_radial l ((s+s⁻¹)/2) * op3583_angle l u
