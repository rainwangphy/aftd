import AFTD.Prelude

/-!
# op3583_angle

Topic: combinatorics   Node: 4c0716f39731

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

The seven nonconstant zonal terms of the degree-seven angular polynomial in dimension eight, indexed by degree minus one. Each term includes its coefficient in the angular polynomial.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

noncomputable def op3583_angle (l : Fin 7) (u : ℝ) : ℝ :=
  ![4*u, 15*(8*u^2-1)/7, 26*u*(10*u^2-3)/7,
    7*(40*u^4-20*u^2+1)/3, 160*u*(56*u^4-40*u^2+5)/63,
    5*(896*u^6-840*u^4+180*u^2-5)/21,
    10*u*(192*u^6-224*u^4+70*u^2-5)/9] l
