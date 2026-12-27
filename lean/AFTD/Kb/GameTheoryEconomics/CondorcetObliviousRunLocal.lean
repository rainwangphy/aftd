import AFTD.Prelude

/-!
# condorcet_oblivious_run_local

Topic: social_choice   Node: 1ce849a7110f

Provenance: helper lemma. OP-4157, IN-2930. Step for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. Tests a proposed coupling or association principle for condorcet_oblivious_sampling_ceiling.

For nonnegative u,v,a,b,e and p,q in [0,1], if v ≤ (a+b+1/10000)u+e then 4pvq³ ≤ (a/64+10^9 b+1/10000)(up)^4+(12a+3b/1000+3/10000)q^4+4e.
-/

open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem condorcet_oblivious_run_local (u v p q a b e : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (h : v ≤ (a+b+1/10000)*u+e) :
    4*p*v*q^3 ≤ (a/64+1000000000*b+1/10000)*(u*p)^4 +
      (12*a+3*b/1000+3/10000)*q^4 + 4*e := by
  have young (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      4*x*y^3 ≤ x^4 + 3*y^4 := by
    have hsq := mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x^2+2*x*y+3*y^2 by positivity)
    nlinarith only [hsq]
  have f : 0 ≤ u*p := mul_nonneg hu hp
  have A : 4*(u*p)*q^3 ≤ (u*p)^4/64 + 12*q^4 := by
    linarith only [young (u*p/4) q (by positivity) hq]
  have B : 4*(u*p)*q^3 ≤ 1000000000*(u*p)^4 + 3*q^4/1000 := by
    linarith only [young (1000*(u*p)) q (by positivity) hq]
  have C : p*q^3 ≤ 1 := by
    simpa using mul_le_mul hp' (pow_le_one₀ hq hq' (n:=3)) (by positivity) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left A ha, mul_le_mul_of_nonneg_left B hb,
    young (u*p) q f hq, mul_le_mul_of_nonneg_left C he,
    mul_le_mul_of_nonneg_left h (show 0 ≤ 4*p*q^3 by positivity)]
