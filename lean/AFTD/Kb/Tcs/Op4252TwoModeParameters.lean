import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignLpTwoModeSignTest
import AFTD.Kb.Tcs.SphericalDesignLpTwoZeroRule
import AFTD.Kb.Tcs.Op4252MomentBranch
import AFTD.Kb.Tcs.Op4252MonicZonalProducts

/-!
# op4252_two_mode_parameters

Topic: combinatorics   Node: 274ef6858b15

Provenance: helper lemma. OP-4252, IN-2617. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

Let n,d be natural with n≥4, d≥8, n²≤2d and d≤n²−2. Write A_i=(i+d−2)/(2i+d−2), B_i=i/(2i+d−2), b_i=B_i A_(i−1) and R_i=i(i−1)/(2(2i+d−4)) as in EvenZonal.A, B, b, R with dimension d. There exist reals p,t,r with 0<p<A_n, 0<t<1, B_n≤t and r≥0, with B_(n+1)<t and, if n≥8, both t≤1/2 and t²≤64/n, satisfying the following conditions. Define the real scalars D=R_(2n+4)−2R_(n+1), q=A_n(p+t)−tp−b_(n+1), L=(p+t)B_n, u=b_(n+1)+L−t, e=D+2L+t²+2tr−1−r. We have q>0 and all three equations
(D−b_(2n+3)+B_n p−A_n t)p=(1−t)(q+b_(n+1)),
(D−b_(n+1)+B_n p−A_n t)q+b_(n+1)b_(n+2)=(1−t)(D−b_(n+1)−b_(2n+3))p+b_n p²,
(D−b_(2n+3)+2L−3t²)r=2(t(t²+L+b_(2n+3)−b_n)−L B_(n−1)).
Also e>0, u≤(1+r)p and et+p b_n−(1+r)u−(t−1)b_(n+1)≥0.
-/

section
open FiniteMoment
namespace SecondBand
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
def s (n d : ℝ) := (n+1)/(d+2*n)
def b0 (n d : ℝ) := n*(d+n-3)/((d+2*n-2)*(d+2*n-4))
variable {n d : ℝ}

private lemma rat_l0 (hn : 8 ≤ n) (hd : 8 ≤ d) :
    -lin n d (s n d) 0 =
    (8*(d-2)*(n + 1)*(d + n - 2)*(d + n - 1)*(d + 2*n - 1)) / ((d + 2*n)^3*(d + 2*n - 4)*(d + 2*n - 2)^2*(d + 2*n + 2)) := by
  unfold lin L J P
  simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero,zero_add,sub_self,one_mul,mul_one]
  simp only [D,u,a,b,f,k,e,s]
  skip
  field_simp (disch := (first | positivity | linarith))
  <;> ring

def num_lA (n d : ℝ) :=
  d^3*(n^2 + 3*n + 4) + d^2*(6*n^3 + 11*n^2 + 7*n - 8) + d*(12*n^4 + 8*n^3 - 26*n^2 - 50*n - 16) + 8*n^5 + 4*n^4 - 8*n^3 + 12*n^2 + 48*n + 32

private lemma pos_lA (hn : 8 ≤ n) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    0 < num_lA n d := by
  have d0 : 0 < d := by nlinarith
  have dd : 0 ≤ n^2-2-d := by linarith only [hu]
  unfold num_lA
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  obtain ⟨y,hy,he⟩ := exists_nonneg_add_of_le hb
  rw [show d = ((8+x)^2+y)/2 by linarith only [he]]
  ring_nf
  positivity

private lemma rat_lA (hn : 8 ≤ n) (hd : 8 ≤ d) :
    -lin n d (s n d) (a n d) =
    ((4*(d-2)*(d + n - 2)*(d + 2*n - 1)) * num_lA n d) / ((d + 2*n)*(d + 2*n - 4)*(d + 2*n - 2)^3*(d + 2*n + 2)*(d + 4*n + 2)*(d + 4*n + 4)) := by
  unfold lin L J P
  try simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero,zero_add,sub_self,one_mul,mul_one]
  simp only [D,u,a,b,f,k,e,s]
  unfold num_lA
  field_simp (disch := (first | positivity | linarith))
  <;> ring

def num_h0 (n d : ℝ) :=
  -3*d^3 + d^2*(4*n^2 - 4*n + 16) + d*(8*n^3 - 28*n^2 - 24*n - 36) - 32*n^3 + 16*n^2 + 32*n - 16

private lemma pos_h0 (hn : 8 ≤ n) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    0 < num_h0 n d := by
  have d0 : 0 < d := by nlinarith
  have dd : 0 ≤ n^2-2-d := by linarith only [hu]
  unfold num_h0
  have pay : 0 ≤ 3*d^2*(n^2-2-d) := by positivity
  apply lt_of_le_of_lt pay
  rw [← sub_pos]
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  obtain ⟨y,hy,he⟩ := exists_nonneg_add_of_le hb
  rw [show d = ((8+x)^2+y)/2 by linarith only [he]]
  ring_nf
  positivity

private lemma rat_h0 (hn : 8 ≤ n) (hd : 8 ≤ d) :
    lin n d (1/2) 0 =
    (((d - 2)*(d + n - 2)) * num_h0 n d) / (8*(d + 2*n - 4)*(d + 2*n - 2)^2*(d + 2*n + 2)*(d + 4*n + 4)) := by
  unfold lin L J P
  simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero,zero_add,sub_self,one_mul,mul_one]
  simp only [D,u,a,b,f,k,e,s]
  unfold num_h0
  field_simp (disch := (first | positivity | linarith))
  <;> ring

def num_hcap (n d : ℝ) :=
  d^5 + d^4*(-5*n^2 - 20*n - 20) + d^3*(4*n^4 + 12*n^3 - 26*n^2 + 80*n + 112) + d^2*(8*n^5 + 44*n^4 - 144*n^3 - 36*n^2 - 120*n - 224) + d*(16*n^5 - 344*n^4 - 112*n^3 + 248*n^2 + 160*n + 112) - 192*n^5 + 160*n^4 + 512*n^3 - 64*n^2 - 160*n + 64

private lemma pos_hcap (hn : 8 ≤ n) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    0 < num_hcap n d := by
  have d0 : 0 < d := by nlinarith
  have dd : 0 ≤ n^2-2-d := by linarith only [hu]
  unfold num_hcap
  have eq : d^5 + d^4*(-5*n^2 - 20*n - 20) + d^3*(4*n^4 + 12*n^3 - 26*n^2 + 80*n + 112) + d^2*(8*n^5 + 44*n^4 - 144*n^3 - 36*n^2 - 120*n - 224) + d*(16*n^5 - 344*n^4 - 112*n^3 + 248*n^2 + 160*n + 112) - 192*n^5 + 160*n^4 + 512*n^3 - 64*n^2 - 160*n + 64 =
      (4*n^8 + 8*n^7 - 160*n^6 - 664*n^5 - 224*n^4 + 2304*n^3 + 2496*n^2 - 1920*n - 2304) + (n^2-2-d)*(-d^4 + d^3*(4*n^2 + 20*n + 22) + d^2*(8*n^3 + 40*n^2 - 120*n - 156) + d*(-4*n^4 + 8*n^3 - 200*n^2 + 360*n + 536) - 4*n^6 - 8*n^5 + 152*n^4 + 456*n^3 + 688*n^2 - 880*n - 1184) := by ring
  rw [eq]
  apply add_pos_of_pos_of_nonneg
  · obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
    ring_nf
    positivity
  apply mul_nonneg dd
  apply le_of_lt
  have pay : 0 ≤ 1*d^3*(n^2-2-d) := by positivity
  apply lt_of_le_of_lt pay
  rw [← sub_pos]
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  obtain ⟨y,hy,he⟩ := exists_nonneg_add_of_le hb
  rw [show d = ((8+x)^2+y)/2 by linarith only [he]]
  ring_nf
  positivity

private lemma rat_hcap (hn : 8 ≤ n) (hd : 8 ≤ d) :
    (D n d - a n d - u n d + e n d*a n d)*lin n d (1/2) 0 +
    (1/4+e n d*a n d)*lin n d (1/2) (a n d) =
    (((d - 2)*(d + n - 2)*(d + 2*n - 1)) * num_hcap n d) / (8*(d + 2*n - 4)*(d + 2*n - 2)^4*(d + 2*n + 2)*(d + 4*n + 2)*(d + 4*n + 4)) := by
  unfold lin L J P
  simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero,zero_add,sub_self,one_mul,mul_one]
  simp only [D,u,a,b,f,k,e,s]
  unfold num_hcap
  field_simp (disch := (first | positivity | linarith))
  <;> ring

def num_H (n d : ℝ) :=
  -5*d^2 + d*(6*n^2 - 6*n + 18) - 40*n^2 - 16*n - 16

private lemma pos_H (hn : 8 ≤ n) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    0 < num_H n d := by
  have d0 : 0 < d := by nlinarith
  have dd : 0 ≤ n^2-2-d := by linarith only [hu]
  unfold num_H
  have eq : -5*d^2 + d*(6*n^2 - 6*n + 18) - 40*n^2 - 16*n - 16 =
      (n^4 - 6*n^3 - 14*n^2 - 4*n - 72) + (n^2-2-d)*(5*d - n^2 + 6*n - 28) := by ring
  rw [eq]
  apply add_pos_of_pos_of_nonneg
  · obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
    ring_nf
    positivity
  apply mul_nonneg dd
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  obtain ⟨y,hy,he⟩ := exists_nonneg_add_of_le hb
  rw [show d = ((8+x)^2+y)/2 by linarith only [he]]
  ring_nf
  positivity

private lemma rat_H (hn : 8 ≤ n) (hd : 8 ≤ d) :
    D n d-u n d-5/6 =
    ((1) * num_H n d) / (6*(d + 2*n - 2)*(d + 4*n + 2)) := by
  simp only [D,u,b,e,b0,s]
  unfold num_H
  field_simp (disch := (first | positivity | linarith))
  <;> ring

def num_u (n d : ℝ) :=
  d^3*(n + 3) + d^2*(n^2 + 5*n - 18) + d*(-16*n^3 - 14*n^2 - 34*n + 24) - 32*n^4 - 16*n^3 + 56*n^2 + 88*n

private lemma pos_u (hn : 8 ≤ n) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    0 < num_u n d := by
  have d0 : 0 < d := by nlinarith
  have dd : 0 ≤ n^2-2-d := by linarith only [hu]
  unfold num_u
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  obtain ⟨y,hy,he⟩ := exists_nonneg_add_of_le hb
  rw [show d = ((8+x)^2+y)/2 by linarith only [he]]
  ring_nf
  positivity

private lemma rat_u (hn : 8 ≤ n) (hd : 8 ≤ d) :
    u n d-2*e n d+b0 n d =
    ((1) * num_u n d) / ((d + 2*n - 4)*(d + 2*n - 2)*(d + 4*n + 2)*(d + 4*n + 4)) := by
  simp only [D,u,b,e,b0,s]
  unfold num_u
  field_simp (disch := (first | positivity | linarith))
  <;> ring

def num_G (n d : ℝ) :=
  -d^3 + d^2*(4*n^2 - 4*n - 10) + d*(24*n^3 + 20*n^2 - 8*n + 16) + 32*n^4 + 32*n^3 - 40*n^2 - 48*n - 32

private lemma pos_G (hn : 8 ≤ n) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    0 < num_G n d := by
  have d0 : 0 < d := by nlinarith
  have dd : 0 ≤ n^2-2-d := by linarith only [hu]
  unfold num_G
  have pay : 0 ≤ 1*d^2*(n^2-2-d) := by positivity
  apply lt_of_le_of_lt pay
  rw [← sub_pos]
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
  obtain ⟨y,hy,he⟩ := exists_nonneg_add_of_le hb
  rw [show d = ((8+x)^2+y)/2 by linarith only [he]]
  ring_nf
  positivity

private lemma rat_G (hn : 8 ≤ n) (hd : 8 ≤ d) :
    D n d-b n d-u n d-(u n d-b0 n d)-1/4 =
    ((d - 4) * num_G n d) / (4*(d + 2*n)*(d + 2*n - 4)*(d + 4*n + 2)*(d + 4*n + 4)) := by
  simp only [D,u,b,e,b0,s]
  unfold num_G
  field_simp (disch := (first | positivity | linarith))
  <;> ring

private lemma rat_s (hn : 8 ≤ n) (hd : 8 ≤ d) :
    1/2-s n d =
    (d - 2) / (2*d + 4*n) := by
  simp only [D,u,b,e,b0,s]
  skip
  field_simp (disch := (first | positivity | linarith))
  <;> ring

lemma cert (hn : 8 ≤ n) (hd : 8 ≤ d) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    0 < -lin n d (s n d) 0 ∧
    0 < -lin n d (s n d) (a n d) ∧
    0 < lin n d (1/2) 0 ∧
    0 < (D n d - a n d - u n d + e n d*a n d)*lin n d (1/2) 0 +
    (1/4+e n d*a n d)*lin n d (1/2) (a n d) ∧
    0 < D n d-u n d-5/6 ∧
    0 < u n d-2*e n d+b0 n d ∧
    0 < D n d-b n d-u n d-(u n d-b0 n d)-1/4 ∧
    0 < 1/2-s n d := by
  have d0 : 0 < d := by linarith
  have n0 : 0 < n := by linarith
  have d1 : 0 < d-2 := by linarith
  have d2 : 0 < d-4 := by linarith
  have d3 : 0 < d+2*n-4 := by linarith
  have d4 : 0 < d+2*n-2 := by linarith
  have d5 : 0 < d+2*n-1 := by linarith
  have d6 : 0 < d+n-2 := by linarith
  have d7 : 0 < d+n-1 := by linarith
  have clA := pos_lA hn hb hu
  have ch0 := pos_h0 hn hb hu
  have chcap := pos_hcap hn hb hu
  have cH := pos_H hn hb hu
  have cu := pos_u hn hb hu
  have cG := pos_G hn hb hu
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · rw [rat_l0 hn hd]; positivity
  · rw [rat_lA hn hd]; positivity
  · rw [rat_h0 hn hd]; positivity
  · rw [rat_hcap hn hd]; positivity
  · rw [rat_H hn hd]; positivity
  · rw [rat_u hn hd]; positivity
  · rw [rat_G hn hd]; positivity
  · rw [rat_s hn hd]; positivity
end
end SecondBand

open FiniteMoment
namespace SecondBand
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def Box (n d T p : ℝ) :=
  let A := a n d
  let B := e n d
  let s := s n d
  let G := D n d - A - u n d + B*A
  let X := T*(1-T)
  0 ≤ p ∧ p < A ∧ s < T ∧ T < 1 ∧
  0 < -lin n d s 0 ∧ 0 < -lin n d s A ∧
  (0 < lin n d T 0 ∨ 0 < G*lin n d T 0 + X*lin n d T A) ∧
  0 < G*lin n d T 0 + (X+B*A)*lin n d T A ∧
  4/5 < D n d-u n d+2*B*s ∧
  3*T^2 < D n d-u n d+2*B*(p+T) ∧
  0 < u n d-2*B+b0 n d+3*B*s+s^2 ∧
  T^2 < D n d-b n d-u n d-(u n d-b0 n d) ∧
  G*p < (A-p)*(s*(1-s)+B*p) ∧ G*p < (A-p)*(X+B*p)

lemma largeBox {n d : ℝ} (hn : 8 ≤ n) (hd : 8 ≤ d) (hb : n^2 ≤ 2*d)
    (hu : d ≤ n^2-2) : Box n d (1/2) 0 := by
  obtain ⟨l0,lA,h0,hA,H,hU,hG,hs⟩ := cert hn hd hb hu
  have na : 0<n := by linarith
  have da : 0<d := by linarith
  have ae : 0<a n d := div_pos (by linarith) (by linarith)
  have be : 0<e n d := div_pos na (by linarith)
  have sp : 0<s n d := by unfold s; positivity
  have su : s n d<1/2 := by linarith
  have s1 : 0 < 1-s n d := by linarith
  unfold Box
  dsimp only
  refine ⟨le_rfl,ae,su,by norm_num,l0,lA,Or.inl h0,?_,?_,?_,?_,?_,?_,?_⟩
  · convert hA using 1
    ring
  · linarith only [H,mul_pos be sp]
  · linarith only [H,be]
  · linarith only [hU,mul_pos be sp,sq_nonneg (s n d)]
  · linarith only [hG]
  · simp only [mul_zero,sub_zero,add_zero]
    positivity
  · simp only [mul_zero,sub_zero,add_zero]
    exact mul_pos ae (by norm_num)

-- The five higher endpoints and two positive floors needed at small n.
private def ceilT (i j : ℕ) : ℚ :=
  if i=4 ∧ j=12 then 515/1000 else if i=4 ∧ j=13 then 555/1000 else
  if i=4 ∧ j=14 then 637/1000 else if i=5 ∧ j=23 then 575/1000 else
  if i=6 ∧ j=34 then 535/1000 else 1/2
private def floorP (i j : ℕ) : ℚ :=
  if i=4 ∧ j=14 then 31/50 else if i=5 ∧ j=23 then 1/2 else 0

private def checkQ (n d T p : ℚ) : Prop :=
  let A := (d+n-2)/(d+2*n-2)
  let B := n/(d+2*n-2)
  let k := -(d-2)/((d+2*n-4)*(d+2*n-2))
  let D := (2*n+4)*(2*n+3)/(2*(d+4*n+4))-n*(n+1)/(d+2*n-2)
  let b := (n+1)*(d+n-2)/((d+2*n)*(d+2*n-2))
  let f := (n+2)*(d+n-1)/((d+2*n+2)*(d+2*n))
  let u := (2*n+3)*(d+2*n)/((d+4*n+4)*(d+4*n+2))
  let b0 := n*(d+n-3)/((d+2*n-2)*(d+2*n-4))
  let lin := fun t v => (D-b+B*v-A*t)*(A*(v+t)-t*v-b) + b*f - (1-t)*(D-b-u)*v - B*(A-k)*v^2 -
    (k-t)*(B*v^2 + (D-A-u+t*(1-t))*v-A*t*(1-t))
  let s := (n+1)/(d+2*n)
  let G := D-A-u+B*A
  let X := T*(1-T)
  0 ≤ p ∧ p < A ∧ s < T ∧ T < 1 ∧
  0 < -lin s 0 ∧ 0 < -lin s A ∧
  (0 < lin T 0 ∨ 0 < G*lin T 0 + X*lin T A) ∧
  0 < G*lin T 0 + (X+B*A)*lin T A ∧
  4/5 < D-u+2*B*s ∧
  3*T^2 < D-u+2*B*(p+T) ∧
  0 < u-2*B+b0+3*B*s+s^2 ∧
  T^2 < D-b-u-(u-b0) ∧
  G*p < (A-p)*(s*(1-s)+B*p) ∧ G*p < (A-p)*(X+B*p)

private lemma liftQ (n d T p : ℚ) (h : checkQ n d T p) : Box n d T p := by
  have ml (x y : ℚ) : x < y ↔ (x:ℝ)<(y:ℝ) := by norm_cast
  have me (x y : ℚ) : x ≤ y ↔ (x:ℝ)≤(y:ℝ) := by norm_cast
  simp only [checkQ,ml,me] at h
  push_cast at h
  exact h

private instance (n d T p : ℚ) : Decidable (checkQ n d T p) := by
  unfold checkQ
  dsimp only
  infer_instance

set_option maxHeartbeats 8000000 in
private lemma small : ∀ n : Fin 8, ∀ d : Fin 48, 4 ≤ n.val → n.val^2 ≤ 2*d.val →
    d.val ≤ n.val^2-2 → checkQ n.val d.val (ceilT n.val d.val) (floorP n.val d.val) := by
  decide +kernel

lemma allBoxes {n d : ℕ} (hn : 4 ≤ n) (hd : 8 ≤ d) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    ∃ T p, Box n d T p ∧ (8 ≤ n → T ≤ 1/2) := by
  by_cases high : 8 ≤ n
  · exact ⟨_,_,largeBox (by exact_mod_cast high) (by exact_mod_cast hd)
      (by exact_mod_cast hb) (by rw [le_sub_iff_add_le]; exact_mod_cast (show d+2 ≤ n^2 by omega)),fun _ => le_rfl⟩
  have nd : d < 48 := by have := Nat.pow_le_pow_left (by omega : n ≤ 7) 2; omega
  have h := liftQ _ _ _ _ (small ⟨n,by omega⟩ ⟨d,nd⟩ hn hb hu)
  simp only [Rat.cast_natCast] at h
  exact ⟨_,_,h,fun hh => False.elim (high hh)⟩
end
end SecondBand

open FiniteMoment
namespace SecondBand
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
-- The quadratic confines the value of the affine residual at the right endpoint.
private lemma upper_sign {G a e p X l m : ℝ} (hg : 0<G) (ha : 0<a)
    (he : 0<e) (hp : 0≤p) (pa : p<a) (eq : G*p=(a-p)*(X+e*p))
    (hl : 0 < l ∨ 0 < G*l+X*m) (hm : 0 < G*l+(X+e*a)*m) :
    0 < (a-p)*l+p*m := by
  have ap : 0 < a-p := sub_pos.mpr pa
  rcases le_total 0 m with pos|neg
  · rcases hl with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos ap h) (mul_nonneg hp pos)
    have H := add_pos_of_pos_of_nonneg h (mul_nonneg (mul_nonneg he.le hp) pos)
    apply pos_of_mul_pos_right _ hg.le
    linarith only [mul_pos ap H,congrArg (fun x => x*m) eq]
  have H := sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg he.le ap.le) neg) hm)
  apply pos_of_mul_pos_right _ hg.le
  linarith only [mul_pos ap H,congrArg (fun x => x*m) eq]

lemma narrow (a e k D b f u s T z : ℝ) (ha : 0<a) (he : 0<e)
    (hc : 0<D-a-u+e*a) (hs : 0<s) (st : s<T) (ht : T<1) (zp : 0≤z) (za : z<a)
    (h00 : 0 < -L a e k D b f u s 0) (h0a : 0 < -L a e k D b f u s a)
    (h10 : 0 < L a e k D b f u T 0 ∨
      0 < (D-a-u+e*a)*L a e k D b f u T 0 + T*(1-T)*L a e k D b f u T a)
    (h1a : 0 < (D-a-u+e*a)*L a e k D b f u T 0 +
      (T*(1-T)+e*a)*L a e k D b f u T a)
    (zs : (D-a-u+e*a)*z < (a-z)*(s*(1-s)+e*z))
    (zt : (D-a-u+e*a)*z < (a-z)*(T*(1-T)+e*z)) :
    ∃ t p : ℝ, s<t ∧ t<T ∧ z<p ∧ p<a ∧ P a e (D-a-u) t p = 0 ∧
      J a e k D b f u t p = 0 := by
  let C := D-a-u
  let x := fun t : ℝ => t*(1-t)
  let r := fun t : ℝ => Real.sqrt ((C+x t)^2+4*e*a*x t)
  let y := fun t : ℝ => (r t-(C+x t))/(2*e)
  have rt (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :
      0 ≤ y t ∧ y t < a ∧ P a e C t (y t) = 0 := by
    have xp : 0 ≤ x t := mul_nonneg h.1 (sub_nonneg.mpr h.2)
    have rp : 0 ≤ r t := Real.sqrt_nonneg _
    have sr : r t^2 = (C+x t)^2+4*e*a*x t := Real.sq_sqrt (by positivity)
    have l : C+x t ≤ r t := by
      nlinarith [show 0 ≤ 4*e*a*x t by positivity]
    have p : 0 < C + x t + 2*e*a := by unfold C; nlinarith
    have g : r t < C+x t+2*e*a := by
      have hC : 0<C+e*a := hc
      nlinarith [show 0 < 4*e*a*(C+e*a) by positivity]
    refine ⟨div_nonneg (sub_nonneg.mpr l) (by positivity),
      (div_lt_iff₀ (by positivity : 0 < 2*e)).mpr (by linarith),?_⟩
    unfold P y
    unfold x at *
    field_simp
    <;> linarith only [sr]
  let H := fun t => L a e k D b f u t (y t)
  have affine (t : ℝ) :
      a*H t = (a-y t)*L a e k D b f u t 0 + y t*L a e k D b f u t a := by
    unfold H L J P
    ring
  have unit (t) (l : s ≤ t) (v : t ≤ T) : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨hs.le.trans l,v.trans ht.le⟩
  have neg : H s < 0 := by
    obtain ⟨l,u,_⟩ := rt s (unit _ le_rfl st.le)
    have v := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr u)
      (neg_pos.mp h00)) (mul_nonpos_of_nonneg_of_nonpos l (neg_pos.mp h0a).le)
    rw [← affine s] at v
    exact neg_of_mul_neg_right v ha.le
  have pos : 0 < H T := by
    obtain ⟨l,u,eq⟩ := rt T (unit _ st.le le_rfl)
    apply pos_of_mul_pos_right _ ha.le
    rw [affine T]
    apply upper_sign hc ha he l u _ h10 h1a
    unfold P C at eq
    linarith only [eq]
  have cont : Continuous H := by
    unfold H L J P y r x
    fun_prop (disch := positivity)
  obtain ⟨t,vt,et⟩ := intermediate_value_Ioo st.le cont.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (H s) (H T) from ⟨neg,pos⟩)
  obtain ⟨l,v⟩ := vt
  obtain ⟨lo,up,eq⟩ := rt t (unit t l.le v.le)
  have mx : s*(1-s) ≤ t*(1-t) ∨ T*(1-T) ≤ t*(1-t) := by
    rcases le_total (s+t) 1 with h|h
    · left; nlinarith only [mul_nonneg (sub_nonneg.mpr l.le) (sub_nonneg.mpr h)]
    right; nlinarith only [mul_nonneg (sub_nonneg.mpr v.le)
      (show 0 ≤ T+t-1 by linarith)]
  have zz : P a e C t z < 0 := by
    unfold P C
    rcases mx with m|m
    · linarith only [zs,mul_le_mul_of_nonneg_left m (sub_pos.mpr za).le]
    linarith only [zt,mul_le_mul_of_nonneg_left m (sub_pos.mpr za).le]
  have xp : 0 < a*t*(1-t) := mul_pos (mul_pos ha (hs.trans l)) (sub_pos.mpr (v.trans ht))
  have yp : 0 < y t := by
    by_contra! h
    have yz := le_antisymm h lo
    rw [yz] at eq
    unfold P at eq
    linarith only [eq,xp]
  have zlo : z < y t := by
    have m := mul_neg_of_pos_of_neg yp zz
    have j := congrArg (fun w => z*w) eq
    unfold P at m j
    have b : 0 < e*z*y t+a*t*(1-t) :=
      add_pos_of_nonneg_of_pos (by positivity) xp
    apply lt_of_mul_lt_mul_right _ b.le
    linarith only [m,j]
  refine ⟨t,y t,l,v,zlo,up,eq,?_⟩
  unfold H L at et
  unfold C at eq
  rw [eq,mul_zero,sub_zero] at et
  exact et
end
end SecondBand

open FiniteMoment
namespace SecondBand
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

-- The inequalities below isolate the two constraints on the secondary quadratic.
lemma finishSigns {A B C D b v u s T z p t : ℝ}
    (ab : A+B=1) (bp : 0 < B) (cp : 0 ≤ C) (cb : C ≤ B) (bs : B ≤ s)
    (be : b=A*s) (ve : v=B*(1-C)) (vu : v ≤ u)
    (pp : 0 < p) (pa : p < A) (tp : 0 < t) (ts : s < t) (tt : t < T) (tu : t < 1)
    (zp : z < p)
    (low : 4/5 < D-u+2*B*s) (high : 3*T^2 < D-u+2*B*(z+T))
    (elp : 0 < u-2*B+v+3*B*s+s^2)
    (gg : T^2 < D-b-u-(u-v))
    (first : (D-u+B*p-A*t)*p=(1-t)*(A*(p+t)-t*p)) :
    let L := (p+t)*B
    let η := b+L-t
    ∃ r : ℝ, 0 ≤ r ∧
      (D-u+2*L-3*t^2)*r=2*(t*(t^2+L+u-v)-L*C) ∧
      0 < D+2*L+t^2+2*t*r-1-r ∧ η ≤ (1+r)*p ∧
      0 ≤ (D+2*L+t^2+2*t*r-1-r)*t+p*v-(1+r)*η-(t-1)*b := by
  intro L η
  let H := D-u+2*L-3*t^2
  let V := t^2+L+u-v
  have bt := bs.trans ts.le
  have lp : 0 < L := mul_pos (add_pos pp tp) bp
  have ls : B*s ≤ L := by unfold L; linarith only [mul_pos bp pp,mul_lt_mul_of_pos_left ts bp]
  have hp : 0 < H := by
    unfold H L
    linarith only [high,mul_lt_mul_of_pos_left zp bp,
      mul_pos (sub_pos.mpr tt) (show 0 < 3*(T+t)-2*B by linarith)]
  have hl : 4*t*(1-2*t) ≤ H := by
    unfold H
    linarith only [low,ls,sq_nonneg (5*t-2)]
  have vp : 0 < V := by unfold V; linarith only [lp,sq_nonneg t,vu]
  have num : 0 ≤ t*V-L*C := by
    unfold V
    linarith only [mul_nonneg tp.le (sq_nonneg t),mul_le_mul_of_nonneg_left vu tp.le,
      mul_le_mul_of_nonneg_left (cb.trans bt) lp.le]
  let r := 2*(t*V-L*C)/H
  have rp : 0 ≤ r := div_nonneg (by positivity) hp.le
  have eq : H*r=2*(t*V-L*C) := mul_div_cancel₀ _ hp.ne'
  refine ⟨r,rp,eq,?_⟩
  have pay : 2*(1-2*t)*r ≤ V := by
    apply le_of_mul_le_mul_left _ tp
    linarith only [eq,mul_le_mul_of_nonneg_right hl rp,mul_nonneg lp.le cp]
  have dlow : 0 < D-1-u+B+B*p := by
    apply pos_of_mul_pos_left _ pp.le
    linarith only [first,congrArg (fun x => x*p) ab,
      mul_pos (mul_pos (sub_pos.mpr pa) tp) (sub_pos.mpr tu)]
  have ep : 0 < D+2*L+t^2+2*t*r-1-r := by
    unfold V L at pay
    unfold L
    linarith only [dlow,pay,elp,mul_pos bp pp,mul_lt_mul_of_pos_left ts bp,
      mul_pos (sub_pos.mpr ts) (show 0 < t+s by linarith)]
  have up : η ≤ (1+r)*p := by
    unfold η L
    have ap : 0 < A := pp.trans pa
    have id := congrArg (fun x => x*t) ab
    linarith only [be,id,mul_lt_mul_of_pos_left ts ap,mul_nonneg rp pp.le,
      mul_pos ap pp,congrArg (fun x => x*p) ab]
  refine ⟨ep,up,?_⟩
  have td : t^2 ≤ T^2 := pow_le_pow_left₀ tp.le tt.le 2
  have margin : u-v ≤ D-b-u-t^2 := by linarith only [gg,td]
  have id : (p+t)*v = L*(1-C) := by unfold L; rw [ve]; ring
  unfold H V at eq
  unfold η
  linarith only [eq,id,mul_le_mul_of_nonneg_left margin tp.le,mul_nonneg rp lp.le,
    mul_nonneg lp.le cp,mul_nonneg rp (show 0 ≤ D-b-u-t^2 by linarith only [margin,vu])]
end
end SecondBand

namespace SecondBand
open FiniteMoment
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {n d : ℝ}

lemma bound_lA (hn : 8 ≤ n) (hd : 8 ≤ d) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    -lin n d (s n d) (a n d) ≤ a n d * (D n d-a n d-u n d+e n d*a n d) := by
  have j : 0 ≤ d^4 + d^3*(10*n - 2) + d^2*(36*n^2 - 20*n) +
      d*(52*n^3 - 76*n^2 - 28*n - 32) - 4*n^5 - 4*n^4 - 132*n^3 - 64*n^2 - 48*n + 64 := by
    obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
    obtain ⟨y,hy,he⟩ := exists_nonneg_add_of_le hb
    rw [show d = ((8+x)^2+y)/2 by linarith only [he]]
    ring_nf
    positivity
  have top : 0 ≤ 4*n*(n^6+9*n^5+23*n^4+2*n^3-62*n^2-108*n-104) := by
    obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
    ring_nf
    positivity
  have v : 4*num_lA n d ≤ (d+2*n)*(d+2*n-4)*(d+2*n+2)*(d+4*n+4)*(n^2+2-d) := by
    unfold num_lA
    linarith only [top,mul_nonneg (sub_nonneg.mpr hu) j]
  rw [rat_lA hn hd,disc (by linarith : 4 ≤ n) hd]
  unfold a
  have d2 : 0<d-2 := by linarith
  have d3 : 0<d+n-2 := by linarith
  have d4 : 0<d+2*n-2 := by linarith
  have d5 : 0<d+2*n-1 := by linarith
  have d6 : 0<d+2*n-4 := by linarith
  have np : 0<n := by linarith
  have dp : 0<d := by linarith
  field_simp (disch := (first | positivity | linarith))
  linarith only [v]

lemma slope (hn : 8 ≤ n) (hd : 8 ≤ d) (t : ℝ) :
    lin n d t (a n d) = lin n d (s n d) (a n d) +
      2*a n d*(D n d-a n d-u n d+e n d*a n d)*(t-s n d) := by
  have ab : a n d+e n d=1 := by
    unfold a e; field_simp (disch := linarith); ring
  unfold lin L J P
  rw [show e n d=1-a n d by linarith only [ab]]
  ring

lemma confine {A B k D b f u s p t n : ℝ}
    (np : 0<n) (ap : 0<A) (ab : A+B=1) (bp : 0<B) (bs : B≤ s) (bu : B≤2/n)
    (su : s≤3/n) (be : b=A*s) (fp : 0≤f) (up : 0≤u) (km : -B ≤ k)
    (pp : 0<p) (pa : p<A) (ts : s<t) (tt : t≤1/2)
    (gp : 0<D-A-u+B*A)
    (la : -(A*(D-A-u+B*A)) + 2*A*(D-A-u+B*A)*(t-s) ≤ L A B k D b f u t A)
    (eq : P A B (D-A-u) t p = 0) (j : J A B k D b f u t p = 0) :
    t^2 ≤ 64/n := by
  let X := t*(1-t)
  let G := D-A-u+B*A
  have sp := bp.trans_le bs
  have tp := sp.trans ts
  have al : A≤1 := by linarith
  have pu := pa.le.trans al
  have xp : 0 ≤ X := mul_nonneg tp.le (by linarith)
  have xu : X ≤ 1 := by unfold X; nlinarith
  have dlow : 1-2*B ≤ D := by
    linarith only [gp,up,ab,mul_le_mul_of_nonneg_left al bp.le]
  have x : (A-p)*(X+B*p)=G*p := by
    unfold X G
    unfold P at eq
    linarith only [eq]
  have zero : G*L A B k D b f u t 0+(X+B*p)*L A B k D b f u t A=0 := by
    have i : (A-p)*L A B k D b f u t 0+p*L A B k D b f u t A=0 := by
      calc
        _ = A*L A B k D b f u t p := by unfold L J P; ring
        _ = 0 := by rw [L,j,eq]; ring
    apply (mul_eq_zero.mp (show p*(G*L A B k D b f u t 0+
      (X+B*p)*L A B k D b f u t A)=0 by
      linear_combination (X+B*p)*i - L A B k D b f u t 0*x)).resolve_left pp.ne'
  have lower : A*(t*(1-t)^2-12/n) ≤ L A B k D b f u t 0 := by
    have m : 1-t-2*B-s ≤ D-b-A*t := by
      rw [be]
      linarith only [dlow,mul_le_mul_of_nonneg_right al sp.le,mul_le_mul_of_nonneg_right al tp.le]
    have h : t*(1-t)^2-12/n ≤ (t-s)*(D-b-A*t)+s*f+(k-t)*X := by
      have i := mul_le_mul_of_nonneg_left m (sub_pos.mpr ts).le
      have j := mul_le_mul_of_nonneg_right km xp
      have l := mul_le_mul_of_nonneg_left xu bp.le
      unfold X at j l ⊢
      linarith only [i,j,l,mul_nonneg sp.le fp,mul_nonneg sp.le tp.le,
        mul_nonneg sp.le bp.le,sq_nonneg s,mul_le_mul_of_nonneg_left
        (show t ≤ 1 by linarith) (show 0 ≤ 2*B+s by positivity),su,bu,show 12/n=2*(3/n)+3*(2/n) by ring]
    apply (mul_le_mul_of_nonneg_left h ap.le).trans
    unfold L J P X
    rw [be]
    exact le_of_eq (by ring)
  have w : X*(2*t-1)-8/n ≤ (X+B*p)*(2*(t-s)-1) := by
    linarith only [mul_le_mul_of_nonneg_left xu sp.le,mul_le_mul_of_nonneg_left pu bp.le,
      mul_nonneg (mul_pos bp pp).le (sub_pos.mpr ts).le,su,bu,show 8/n=2*(3/n)+2/n by ring]
  have o : t*(1-t)^2-12/n+(X+B*p)*(2*(t-s)-1) ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ (mul_pos ap (show 0<G from gp))
    change -(A*G)+2*A*G*(t-s) ≤ L A B k D b f u t A at la
    linarith only [zero,mul_le_mul_of_nonneg_left lower (show 0≤G from gp.le),
      mul_le_mul_of_nonneg_left la (add_nonneg xp (mul_pos bp pp).le)]
  unfold X at w o
  linarith only [w,o,mul_le_mul_of_nonneg_left tt (sq_nonneg t),show 0<1/n by positivity,show 64/n=2*(12/n+8/n)+24*(1/n) by ring]

lemma tight (hn : 8 ≤ n) (hd : 8 ≤ d) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2)
    {p t : ℝ} (pp : 0<p) (pa : p<a n d) (ts : s n d<t) (tt : t≤1/2)
    (gp : 0<D n d-a n d-u n d+e n d*a n d)
    (eq : P (a n d) (e n d) (D n d-a n d-u n d) t p = 0)
    (j : J (a n d) (e n d) (k n d) (D n d) (b n d) (f n d) (u n d) t p = 0) :
    t^2 ≤ 64/n := by
  have np : 0<n := by linarith
  have dp : 0<d := by linarith
  have d1 : 0<d+n-1 := by linarith
  have d4 : 0<d+2*n-2 := by linarith
  have d6 : 0<d+2*n-4 := by linarith
  have ab : a n d+e n d=1 := by unfold a e; field_simp (disch := (first | positivity | linarith)); ring
  have bs : e n d ≤ s n d := by
    unfold e s; rw [div_le_div_iff₀ d4 (by positivity)]; linarith
  have bu : e n d ≤ 2/n := by
    unfold e; rw [div_le_div_iff₀ d4 np]; linarith
  have su : s n d ≤ 3/n := by
    unfold s; rw [div_le_div_iff₀ (by positivity) np]; linarith
  have be : b n d = a n d*s n d := by unfold b a s; rw [div_mul_div_comm]; ring
  have km : -e n d ≤ k n d := by
    unfold e k
    rw [← neg_div,div_le_div_iff₀ d4 (mul_pos d6 d4)]
    have h : d-2 ≤ n*(d+2*n-4) := by
      linarith only [mul_le_mul_of_nonneg_right (show 1≤n by linarith) d6.le,hn]
    linarith only [mul_le_mul_of_nonneg_right h d4.le]
  apply confine np (pp.trans pa) ab (div_pos np d4) bs bu su be
    (by unfold f; positivity) (by unfold u; positivity) km pp pa ts tt gp _ eq j
  change _ ≤ lin n d t (a n d)
  rw [slope hn hd]
  linarith only [bound_lA hn hd hb hu]
end
end SecondBand

namespace SecondBand
open EvenZonal hiding P
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000


end
end SecondBand
end
open EvenZonal
set_option maxHeartbeats 4000000
set_option maxRecDepth 5200
open SecondBand
open FiniteMoment hiding b D G P

theorem op4252_two_mode_parameters {n d : ℕ} (hd : 8 ≤ d) (hn : 4 ≤ n) (hb : n^2 ≤ 2*d) (hu : d ≤ n^2-2) :
    ∃ p t r : ℝ, 0 < p ∧ p < A d n ∧ 0 < t ∧ t < 1 ∧ B d n ≤ t ∧ 0 ≤ r ∧ B d (n+1) < t ∧
    (8 ≤ n → t ≤ 1/2 ∧ t^2 ≤ 64/(n:ℝ)) ∧
    let D := R d (2*n+4)-2*R d (n+1)
    let q := A d n*(p+t)-t*p-EvenZonal.b d (n+1)
    let L := (p+t)*B d n
    let u := EvenZonal.b d (n+1)+L-t
    let e := D+2*L+t^2+2*t*r-1-r
    0 < q ∧
    (D-EvenZonal.b d (2*n+3)+B d n*p-A d n*t)*p = (1-t)*(q+EvenZonal.b d (n+1)) ∧
    (D-EvenZonal.b d (n+1)+B d n*p-A d n*t)*q+EvenZonal.b d (n+1)*EvenZonal.b d (n+2) =
      (1-t)*(D-EvenZonal.b d (n+1)-EvenZonal.b d (2*n+3))*p+EvenZonal.b d n*p^2 ∧
    (D-EvenZonal.b d (2*n+3)+2*L-3*t^2)*r =
      2*(t*(t^2+L+EvenZonal.b d (2*n+3)-EvenZonal.b d n)-L*B d (n-1)) ∧
    0 < e ∧ u ≤ (1+r)*p ∧ 0 ≤ e*t+p*EvenZonal.b d n-(1+r)*u-(t-1)*EvenZonal.b d (n+1) := by
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have d8 : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hb' : (n:ℝ)^2 ≤ 2*d := by exact_mod_cast hb
  have hu' : (d:ℝ) ≤ (n:ℝ)^2-2 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show d+2 ≤ n^2 by omega)
  have np : (0:ℝ) < n := by linarith
  have dp : (0:ℝ) < d := by linarith
  have d2 : 0 < (d:ℝ)-2 := by linarith
  have d3 : 0 < (d:ℝ)+n-2 := by linarith
  have d4 : 0 < (d:ℝ)+2*n-2 := by linarith
  have d5 : 0 < (d:ℝ)+2*n-1 := by linarith
  have d6 : 0 < (d:ℝ)+2*n-4 := by linarith
  have d7 : 0 < (n:ℝ)^2+2-d := by linarith
  have dc : 0 < FiniteMoment.D n d-a n d-u n d+e n d*a n d := by
    rw [disc n4 d8]; positivity
  have bp : 0 < e n d := div_pos np d4
  have sp : 0 < s n d := by unfold s; positivity
  obtain ⟨T,z,box,top⟩ := allBoxes hn hd hb hu
  obtain ⟨zn,za,st,tu,l0,lA,h0,hA,low,high,elp,gg,zs,zt⟩ := box
  obtain ⟨t,p,ts,tt,zl,ph,h₁,h₂⟩ :=
    narrow (a n d) (e n d) (k n d) (FiniteMoment.D n d) (FiniteMoment.b n d) (f n d) (u n d)
      (s n d) T z (div_pos d3 d4) bp dc sp st tu zn za l0 lA h0 hA zs zt
  have pl := zn.trans_lt zl
  have tl := sp.trans ts
  have th := tt.trans tu
  have tight0 (hn8 : 8 ≤ n) : t ≤ 1/2 ∧ t^2 ≤ 64/(n:ℝ) := by
    have h := tt.le.trans (top hn8)
    exact ⟨h,tight (by exact_mod_cast hn8) d8 hb' hu' pl ph ts h dc h₁ h₂⟩
  have st0 : B d (n+1) < t := by
    rw [show B d (n+1) = s n d by unfold B s; push_cast; ring]
    exact ts
  have eq0 : e n d * (a n d - k n d) = b0 n d := by
    unfold e a k b0
    field_simp (disch := (first | positivity | linarith))
    ring
  have h1 : (FiniteMoment.D n d-u n d+e n d*p-a n d*t)*p=(1-t)*(a n d*(p+t)-t*p) := by
    unfold FiniteMoment.P at h₁
    linear_combination h₁
  have h2 : (FiniteMoment.D n d-FiniteMoment.b n d+e n d*p-a n d*t)*(a n d*(p+t)-t*p-FiniteMoment.b n d)+FiniteMoment.b n d*f n d =
      (1-t)*(FiniteMoment.D n d-FiniteMoment.b n d-u n d)*p+b0 n d*p^2 := by
    unfold J at h₂
    rw [eq0] at h₂
    linarith only [h₂]
  have pos := FiniteMoment.signq n4 d8 hb' hu' pl ph tl h1 h2
  have A0 : A d n = FiniteMoment.a n d := by unfold A FiniteMoment.a; ring
  have B0 : B d n = FiniteMoment.e n d := by unfold B FiniteMoment.e; ring
  have bv : EvenZonal.b d n = (n:ℝ)*(d+n-3)/((d+2*n-2)*(d+2*n-4)) := by
    unfold EvenZonal.b A B
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,div_mul_div_comm]
    ring
  have b1 : EvenZonal.b d (n+1) = FiniteMoment.b n d := by
    unfold EvenZonal.b A B FiniteMoment.b
    rw [Nat.add_sub_cancel]; push_cast; rw [div_mul_div_comm]; ring
  have b2 : EvenZonal.b d (n+2) = FiniteMoment.f n d := by
    unfold EvenZonal.b A B FiniteMoment.f
    rw [show n+2-1=n+1 by omega]; push_cast; rw [div_mul_div_comm]; ring
  have b3 : EvenZonal.b d (2*n+3) = FiniteMoment.u n d := by
    unfold EvenZonal.b A B FiniteMoment.u
    rw [show 2*n+3-1=2*n+2 by omega]; push_cast; rw [div_mul_div_comm]; ring
  have D0 : R d (2*n+4)-2*R d (n+1) = FiniteMoment.D n d := by
    unfold FiniteMoment.D R
    push_cast
    field_simp (disch := (first | positivity | linarith))
    ring
  have C0 : B d (n-1) = ((n:ℝ)-1)/(d+2*n-4) := by
    unfold B
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    ring
  have ab : a n d + e n d = 1 := by unfold a e; field_simp (disch := (first | positivity | linarith)); ring
  have cp : 0 ≤ B d (n-1) := by rw [C0]; exact div_nonneg (by linarith) d6.le
  have cb : B d (n-1) ≤ e n d := by
    rw [C0]; unfold e; rw [div_le_div_iff₀ d6 d4]; linarith
  have bs : e n d ≤ s n d := by
    unfold e s
    rw [div_le_div_iff₀ d4 (by positivity)]
    linarith
  have be : FiniteMoment.b n d = a n d * s n d := by unfold FiniteMoment.b a s; rw [div_mul_div_comm]; ring
  have ve : b0 n d = e n d * (1-B d (n-1)) := by
    rw [C0]; unfold b0 e; field_simp (disch := (first | positivity | linarith)); ring
  have vu := MonicOrder.bmono (show 5 ≤ d by omega) (show n ≤ 2*n+3 by omega)
  rw [bv,b3] at vu
  obtain ⟨r,rp,eq,ep,up,gp⟩ :=
    finishSigns ab bp cp cb bs be ve vu pl ph tl ts tt th zl low high elp gg h1
  refine ⟨p,t,r,pl,by rw [A0]; exact ph,tl,th,by rw [B0]; exact bs.trans ts.le,rp,st0,tight0,?_⟩
  dsimp only
  rw [D0,A0,B0,b1,b2,b3,bv,sub_add_cancel]
  exact ⟨pos,h1,h2,eq,ep,up,gp⟩
