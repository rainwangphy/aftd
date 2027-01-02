import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCountCompress
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# f3_inner_arithmetic

Topic: combinatorics   Node: 050201ae3628

Provenance: helper lemma. OP-4931, first campaign. Follow-up to arXiv:2612.49715, Section 6 and the full dimension result for OP-4857. See the technique note 2027-01-01-op-4857-2 and experiment 102595.

For Q≥27 and 2y≤Q, impose the filling cost, moment, balanced and four-part benchmark inequalities on a putative incomplete level of size a<Q and total weight T. If T+3a(Q−a)+D≤Q²+2(Q+y−a)² then 8a<7Q, 36D+5Q²<9(Q+y−a)Q and 100(Q+y−a)≤71Q.
-/

set_option maxHeartbeats 1200000
namespace TriN

variable {q y a T D : ℤ}

set_option maxHeartbeats 800000 in
theorem quarter (hq : 27 ≤ q) (hy : 0 ≤ y)
    (cost : 3*a ≤ 5*(q+y-a))
    (mom : 2*(3*q)*T + 3*q*(q+y)^2 ≤ 3*a*(q+y)*(3*q-(q+y)) + 3*(q+y)^3)
    (balanced : 2*q^2 + 3*y^2 ≤ 2*T+1) : q ≤ 4*y := by
  by_contra! low
  have p : 0 < q := by omega
  have high : 32 < q^2 := by nlinarith only [hq]
  have c := mul_le_mul_of_nonneg_right cost
    (show 0 ≤ (q+y)*(2*q-y) from mul_nonneg (by omega) (by omega))
  have w := mul_le_mul_of_nonneg_left balanced p.le
  have u := mul_pos p (sub_pos.mpr high)
  have v := mul_nonneg (sq_nonneg q) (show 0 ≤ q-4*y by omega)
  have z := mul_nonneg (sq_nonneg y) (show 0 ≤ 8*q-3*y by omega)
  linarith only [mom,c,w,u,v,z]

set_option maxHeartbeats 800000 in
theorem upper_holes (hq : 0 < q) (hy : 0 ≤ y) (hy' : 2*y ≤ q)
    (mom : 2*(3*q)*T + 3*q*(q+y)^2 ≤ 3*a*(q+y)*(3*q-(q+y)) + 3*(q+y)^3)
    (strong : 799*q^2 + 1980*y^2 ≤ 720*T + 480*q*y) :
    10*(q-a) + 2*y < 3*q := by
  by_contra! big
  have h := mul_le_mul_of_nonneg_right big
    (show 0 ≤ (q+y)*(2*q-y) from mul_nonneg (by omega) (by omega))
  have w := mul_le_mul_of_nonneg_left strong hq.le
  have p : 0 ≤ q-2*y := by omega
  have c := mul_nonneg p (sq_nonneg q)
  have d := mul_nonneg hq.le (sq_nonneg (q-2*y))
  linarith only [mom,h,w,pow_pos hq 3,c,d,pow_nonneg p 3]

set_option maxHeartbeats 800000 in
theorem lower_holes (hq : 0 < q) (hy : 2*y ≤ q) (cost : 3*a ≤ 5*(q+y-a))
    (hd : 0 ≤ D)
    (slack : 720*D + 79*q^2 + 540*y^2 + 2160*q*(q-a) ≤
      480*q*y + 2880*y*(q-a) + 3600*(q-a)^2) :
    8*a < 7*q := by
  by_contra! few
  have c := mul_nonneg (show 0 ≤ 8*(q-a)-(3*q-5*y) by omega)
    (show 0 ≤ 8*(108*q-144*y)-180*(8*(q-a)+3*q-5*y) by omega)
  have u := mul_nonneg hq.le (show 0 ≤ q-2*y by omega)
  linarith only [slack,hd,c,pow_pos hq 2,u,sq_nonneg (q-2*y)]

set_option maxHeartbeats 800000 in
theorem slack_cut (hq : 0 < q) (hy : 2*y ≤ q)
    (low : 8*a < 7*q) (high : 10*(q-a)+2*y < 3*q)
    (slack : 720*D + 79*q^2 + 540*y^2 + 2160*q*(q-a) ≤
      480*q*y + 2880*y*(q-a) + 3600*(q-a)^2) :
    36*D + 5*q^2 < 9*(q+y-a)*q := by
  have h : 0 < 8*(q-a)-q := by omega
  have k : 0 < 3*q-2*y-10*(q-a) := by omega
  have u : 0 ≤ q-2*y := by omega
  have c := mul_nonneg u (show 0 ≤ 84*q-135*y by omega)
  linarith only [slack,mul_pos h k,mul_pos hq k,mul_nonneg u h.le,c]

end TriN

theorem f3_inner_arithmetic (Q y a T : ℕ) (hq : 27 ≤ Q) (hy : 2*y ≤ Q)
    (ha : a < Q) (cost : 3*a ≤ 5*(Q+y-a))
    (mom : 2*(3*Q)*T + 3*Q*(Q+y)^2 ≤ 3*a*(Q+y)*(3*Q-(Q+y)) + 3*(Q+y)^3)
    (balanced : 2*Q^2 + 3*y^2 ≤ 2*T+1)
    (strong : Q ≤ 4*y → 40*Q^2 + 99*y^2 ≤ 36*T + 24*Q*y + 36)
    (D : ℕ) (slack : T + 3*a*(Q-a) + D ≤ Q^2 + 2*(Q+y-a)^2) :
    8*a < 7*Q ∧ 36*D + 5*Q^2 < 9*(Q+y-a)*Q ∧ 100*(Q+y-a) ≤ 71*Q := by
  have hsize : a ≤ Q+y := by omega
  have hcap : Q+y ≤ 3*Q := by omega
  zify [ha.le,hsize,hcap] at hq hy cost mom balanced strong slack ⊢
  have p : (0 : ℤ) < Q := by omega
  have qtr := TriN.quarter hq (Int.natCast_nonneg y) cost mom balanced
  have sharp : 799*(Q:ℤ)^2 + 1980*(y:ℤ)^2 ≤ 720*T + 480*(Q:ℤ)*y := by
    nlinarith only [hq,strong qtr]
  have tight : 720*(D:ℤ) + 79*(Q:ℤ)^2 + 540*(y:ℤ)^2 + 2160*(Q:ℤ)*((Q:ℤ)-a) ≤
      480*(Q:ℤ)*y + 2880*(y:ℤ)*((Q:ℤ)-a) + 3600*((Q:ℤ)-a)^2 := by
    linarith only [sharp,slack]
  have lo := TriN.lower_holes p hy cost (Int.natCast_nonneg D) tight
  have hi := TriN.upper_holes p (Int.natCast_nonneg y) hy mom sharp
  exact ⟨lo,TriN.slack_cut p hy lo hi tight,by omega⟩
