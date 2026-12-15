import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Pack
import AFTD.Kb.Tcs.Op3583PackMono
import AFTD.Kb.Tcs.Op3583PackConst
import AFTD.Kb.Tcs.Op3583PackAdd
import AFTD.Kb.Tcs.Op3583PackMul
import AFTD.Kb.Tcs.Op3583PackPow
import AFTD.Kb.Tcs.Op3583PackCompare

/-!
# op3583_seventh_neg_certificate

Topic: combinatorics   Node: b410a5c860d0

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Section 4.4, the sign of the paired contribution for the 240-point bound in dimension eight.

For nonnegative x, y, z, put Y = 1+z, X = Y+y and u = -1/(1+x). The cleared expression in the display is at least y².
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_seventh_neg_certificate (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let Y := z + 1
    let X := Y + y
    let v := x + 1
    let u := (-1) / v
    let r1 := 112*X^6+168*X^4+42*X^2+1
    let s1 := 112*Y^6+168*Y^4+42*Y^2+1
    let r2 := 168*X^5+140*X^3+15*X
    let s2 := 168*Y^5+140*Y^3+15*Y
    let r3 := 224*X^4+96*X^2+3
    let s3 := 224*Y^4+96*Y^2+3
    let r4 := 16*X^3+3*X
    let s4 := 16*Y^3+3*Y
    let r5 := 18*X^2+1
    let s5 := 18*Y^2+1
    let r6 := X
    let s6 := Y
    let D := (r1*s1)*(r2*s2)*(r3*s3)*(r4*s4)*(r5*s5)*(r6*s6)
    y^2 ≤ 63 * D * ((X^7-Y^7)^2 + (X*Y)^7*(
      (4*u)*(r1-s1)^2/(r1*s1) +
      (15*(8*u^2-1)/7)*(r2-s2)^2/(r2*s2) +
      (26*u*(10*u^2-3)/7)*(r3-s3)^2/(r3*s3) +
      (7*(40*u^4-20*u^2+1)/3)*(r4-s4)^2/(r4*s4) +
      (160*u*(56*u^4-40*u^2+5)/63)*(r5-s5)^2/(r5*s5) +
      (5*(896*u^6-840*u^4+180*u^2-5)/21)*(r6-s6)^2/(r6*s6))) := by
  intro Y X v u r1 s1 r2 s2 r3 s3 r4 s4 r5 s5 r6 s6 D
  have px : op3583_pack x y z 1 0 x (2^160) 1 := by
    simpa using op3583_pack_mono x y z 1 0 0 1
  have py : op3583_pack x y z 0 1 y ((2^160)^8) 1 := by
    simpa only [Nat.cast_one,pow_zero,pow_one,one_mul,mul_one] using op3583_pack_mono x y z 0 1 0 1
  have pz : op3583_pack x y z 0 0 z ((2^160)^320) 1 := by
    have hp := op3583_pack_mono x y z 0 0 1 1
    rw [Nat.cast_one,pow_zero,pow_zero,pow_one,one_mul,one_mul,one_mul] at hp
    exact hp
  have pv := (op3583_pack_add px (op3583_pack_const x y z 1))
  have pY := (op3583_pack_add pz (op3583_pack_const x y z 1))
  have pX := (op3583_pack_add pY py)
  have pr1 := (op3583_pack_add (op3583_pack_add (op3583_pack_add (op3583_pack_mul (op3583_pack_const x y z 112) (op3583_pack_pow pX 6)) (op3583_pack_mul (op3583_pack_const x y z 168) (op3583_pack_pow pX 4))) (op3583_pack_mul (op3583_pack_const x y z 42) (op3583_pack_pow pX 2))) (op3583_pack_const x y z 1))
  have ps1 := (op3583_pack_add (op3583_pack_add (op3583_pack_add (op3583_pack_mul (op3583_pack_const x y z 112) (op3583_pack_pow pY 6)) (op3583_pack_mul (op3583_pack_const x y z 168) (op3583_pack_pow pY 4))) (op3583_pack_mul (op3583_pack_const x y z 42) (op3583_pack_pow pY 2))) (op3583_pack_const x y z 1))
  have pd1 := (op3583_pack_mul pr1 ps1)
  have pA1 := (op3583_pack_add (op3583_pack_pow pr1 2) (op3583_pack_pow ps1 2))
  have pB1 := (op3583_pack_mul (op3583_pack_const x y z 2) pd1)
  have pr2 := (op3583_pack_add (op3583_pack_add (op3583_pack_mul (op3583_pack_const x y z 168) (op3583_pack_pow pX 5)) (op3583_pack_mul (op3583_pack_const x y z 140) (op3583_pack_pow pX 3))) (op3583_pack_mul (op3583_pack_const x y z 15) pX))
  have ps2 := (op3583_pack_add (op3583_pack_add (op3583_pack_mul (op3583_pack_const x y z 168) (op3583_pack_pow pY 5)) (op3583_pack_mul (op3583_pack_const x y z 140) (op3583_pack_pow pY 3))) (op3583_pack_mul (op3583_pack_const x y z 15) pY))
  have pd2 := (op3583_pack_mul pr2 ps2)
  have pA2 := (op3583_pack_add (op3583_pack_pow pr2 2) (op3583_pack_pow ps2 2))
  have pB2 := (op3583_pack_mul (op3583_pack_const x y z 2) pd2)
  have pr3 := (op3583_pack_add (op3583_pack_add (op3583_pack_mul (op3583_pack_const x y z 224) (op3583_pack_pow pX 4)) (op3583_pack_mul (op3583_pack_const x y z 96) (op3583_pack_pow pX 2))) (op3583_pack_const x y z 3))
  have ps3 := (op3583_pack_add (op3583_pack_add (op3583_pack_mul (op3583_pack_const x y z 224) (op3583_pack_pow pY 4)) (op3583_pack_mul (op3583_pack_const x y z 96) (op3583_pack_pow pY 2))) (op3583_pack_const x y z 3))
  have pd3 := (op3583_pack_mul pr3 ps3)
  have pA3 := (op3583_pack_add (op3583_pack_pow pr3 2) (op3583_pack_pow ps3 2))
  have pB3 := (op3583_pack_mul (op3583_pack_const x y z 2) pd3)
  have pr4 := (op3583_pack_add (op3583_pack_mul (op3583_pack_const x y z 16) (op3583_pack_pow pX 3)) (op3583_pack_mul (op3583_pack_const x y z 3) pX))
  have ps4 := (op3583_pack_add (op3583_pack_mul (op3583_pack_const x y z 16) (op3583_pack_pow pY 3)) (op3583_pack_mul (op3583_pack_const x y z 3) pY))
  have pd4 := (op3583_pack_mul pr4 ps4)
  have pA4 := (op3583_pack_add (op3583_pack_pow pr4 2) (op3583_pack_pow ps4 2))
  have pB4 := (op3583_pack_mul (op3583_pack_const x y z 2) pd4)
  have pr5 := (op3583_pack_add (op3583_pack_mul (op3583_pack_const x y z 18) (op3583_pack_pow pX 2)) (op3583_pack_const x y z 1))
  have ps5 := (op3583_pack_add (op3583_pack_mul (op3583_pack_const x y z 18) (op3583_pack_pow pY 2)) (op3583_pack_const x y z 1))
  have pd5 := (op3583_pack_mul pr5 ps5)
  have pA5 := (op3583_pack_add (op3583_pack_pow pr5 2) (op3583_pack_pow ps5 2))
  have pB5 := (op3583_pack_mul (op3583_pack_const x y z 2) pd5)
  have pr6 := (op3583_pack_mul (op3583_pack_const x y z 1) pX)
  have ps6 := (op3583_pack_mul (op3583_pack_const x y z 1) pY)
  have pd6 := (op3583_pack_mul pr6 ps6)
  have pA6 := (op3583_pack_add (op3583_pack_pow pr6 2) (op3583_pack_pow ps6 2))
  have pB6 := (op3583_pack_mul (op3583_pack_const x y z 2) pd6)
  have pd := (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul pd1 pd2) pd3) pd4) pd5) pd6)
  have pK := (op3583_pack_mul (op3583_pack_mul (op3583_pack_const x y z 63) (op3583_pack_pow pv 6)) pd)
  have pR := (op3583_pack_pow (op3583_pack_mul pX pY) 7)
  have pM1 := (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul pR pd2) pd3) pd4) pd5) pd6)
  have pU1 := (op3583_pack_const x y z 0)
  have pW1 := (op3583_pack_mul (op3583_pack_const x y z 252) (op3583_pack_pow pv 5))
  have pM2 := (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul pR pd1) pd3) pd4) pd5) pd6)
  have pU2 := (op3583_pack_mul (op3583_pack_const x y z 1080) (op3583_pack_pow pv 4))
  have pW2 := (op3583_pack_mul (op3583_pack_const x y z 135) (op3583_pack_pow pv 6))
  have pM3 := (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul pR pd1) pd2) pd4) pd5) pd6)
  have pU3 := (op3583_pack_mul (op3583_pack_const x y z 702) (op3583_pack_pow pv 5))
  have pW3 := (op3583_pack_mul (op3583_pack_const x y z 2340) (op3583_pack_pow pv 3))
  have pM4 := (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul pR pd1) pd2) pd3) pd5) pd6)
  have pU4 := (op3583_pack_add (op3583_pack_mul (op3583_pack_const x y z 5880) (op3583_pack_pow pv 2)) (op3583_pack_mul (op3583_pack_const x y z 147) (op3583_pack_pow pv 6)))
  have pW4 := (op3583_pack_mul (op3583_pack_const x y z 2940) (op3583_pack_pow pv 4))
  have pM5 := (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul pR pd1) pd2) pd3) pd4) pd6)
  have pU5 := (op3583_pack_mul (op3583_pack_const x y z 6400) (op3583_pack_pow pv 3))
  have pW5 := (op3583_pack_add (op3583_pack_mul (op3583_pack_const x y z 8960) pv) (op3583_pack_mul (op3583_pack_const x y z 800) (op3583_pack_pow pv 5)))
  have pM6 := (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul (op3583_pack_mul pR pd1) pd2) pd3) pd4) pd5)
  have pU6 := (op3583_pack_add (op3583_pack_const x y z 13440) (op3583_pack_mul (op3583_pack_const x y z 2700) (op3583_pack_pow pv 4)))
  have pW6 := (op3583_pack_add (op3583_pack_mul (op3583_pack_const x y z 12600) (op3583_pack_pow pv 2)) (op3583_pack_mul (op3583_pack_const x y z 75) (op3583_pack_pow pv 6)))
  have pLeft := (op3583_pack_add (op3583_pack_add (op3583_pack_add (op3583_pack_add (op3583_pack_add (op3583_pack_add (op3583_pack_mul pK (op3583_pack_add (op3583_pack_pow pX 14) (op3583_pack_pow pY 14))) (op3583_pack_mul pM1 (op3583_pack_add (op3583_pack_mul pU1 pA1) (op3583_pack_mul pW1 pB1)))) (op3583_pack_mul pM2 (op3583_pack_add (op3583_pack_mul pU2 pA2) (op3583_pack_mul pW2 pB2)))) (op3583_pack_mul pM3 (op3583_pack_add (op3583_pack_mul pU3 pA3) (op3583_pack_mul pW3 pB3)))) (op3583_pack_mul pM4 (op3583_pack_add (op3583_pack_mul pU4 pA4) (op3583_pack_mul pW4 pB4)))) (op3583_pack_mul pM5 (op3583_pack_add (op3583_pack_mul pU5 pA5) (op3583_pack_mul pW5 pB5)))) (op3583_pack_mul pM6 (op3583_pack_add (op3583_pack_mul pU6 pA6) (op3583_pack_mul pW6 pB6))))
  have pRight := (op3583_pack_add (op3583_pack_add (op3583_pack_add (op3583_pack_add (op3583_pack_add (op3583_pack_add (op3583_pack_add (op3583_pack_mul (op3583_pack_mul pK (op3583_pack_const x y z 2)) pR) (op3583_pack_mul pM1 (op3583_pack_add (op3583_pack_mul pU1 pB1) (op3583_pack_mul pW1 pA1)))) (op3583_pack_mul pM2 (op3583_pack_add (op3583_pack_mul pU2 pB2) (op3583_pack_mul pW2 pA2)))) (op3583_pack_mul pM3 (op3583_pack_add (op3583_pack_mul pU3 pB3) (op3583_pack_mul pW3 pA3)))) (op3583_pack_mul pM4 (op3583_pack_add (op3583_pack_mul pU4 pB4) (op3583_pack_mul pW4 pA4)))) (op3583_pack_mul pM5 (op3583_pack_add (op3583_pack_mul pU5 pB5) (op3583_pack_mul pW5 pA5)))) (op3583_pack_mul pM6 (op3583_pack_add (op3583_pack_mul pU6 pB6) (op3583_pack_mul pW6 pA6)))) (op3583_pack_mul (op3583_pack_pow py 2) (op3583_pack_pow pv 6)))
  have hh := op3583_pack_compare hx hy hz pLeft pRight (by decide +kernel)
    (by decide +kernel) 18300 (2^159*((2^160)^18300-1)/(2^160-1))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, one_mul] at hh
  simp only [← show Y = z + 1 from rfl,
    ← show X = Y + y from rfl,
    ← show v = x + 1 from rfl,
    ← show r1 = 112*X^6+168*X^4+42*X^2+1 from rfl,
    ← show s1 = 112*Y^6+168*Y^4+42*Y^2+1 from rfl,
    ← show r2 = 168*X^5+140*X^3+15*X from rfl,
    ← show s2 = 168*Y^5+140*Y^3+15*Y from rfl,
    ← show r3 = 224*X^4+96*X^2+3 from rfl,
    ← show s3 = 224*Y^4+96*Y^2+3 from rfl,
    ← show r4 = 16*X^3+3*X from rfl,
    ← show s4 = 16*Y^3+3*Y from rfl,
    ← show r5 = 18*X^2+1 from rfl,
    ← show s5 = 18*Y^2+1 from rfl] at hh
  have hY : 0 < Y := by unfold Y; positivity
  have hX : 0 < X := by unfold X; positivity
  have hv : 0 < v := by unfold v; positivity
  have hr1 : 0 < r1 := by unfold r1; positivity
  have hs1 : 0 < s1 := by unfold s1; positivity
  have hr2 : 0 < r2 := by unfold r2; positivity
  have hs2 : 0 < s2 := by unfold s2; positivity
  have hr3 : 0 < r3 := by unfold r3; positivity
  have hs3 : 0 < s3 := by unfold s3; positivity
  have hr4 : 0 < r4 := by unfold r4; positivity
  have hs4 : 0 < s4 := by unfold s4; positivity
  have hr5 : 0 < r5 := by unfold r5; positivity
  have hs5 : 0 < s5 := by unfold s5; positivity
  have hr6 : 0 < r6 := by unfold r6; positivity
  have hs6 : 0 < s6 := by unfold s6; positivity
  dsimp only [D,u,r6,s6]
  apply le_of_mul_le_mul_right _ (show 0 < v^6 by positivity)
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) hh
