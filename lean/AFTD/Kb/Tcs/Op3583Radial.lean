import AFTD.Prelude

/-!
# op3583_radial

Topic: combinatorics   Node: 33f70b9b32c5

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

The seven radial polynomials for the fourteenth power in dimension eight, indexed by harmonic degree minus one, scaled to primitive integer coefficients.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

def op3583_radial (l : Fin 7) (t : ℝ) : ℝ :=
  ![112*t^6+168*t^4+42*t^2+1,168*t^5+140*t^3+15*t,
    224*t^4+96*t^2+3,16*t^3+3*t,18*t^2+1,t,1] l
