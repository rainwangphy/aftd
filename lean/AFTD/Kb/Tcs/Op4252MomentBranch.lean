import AFTD.Prelude
import AFTD.Kb.Tcs.Op4252MonicZonalProducts

/-!
# op4252_moment_branch

Topic: combinatorics   Node: 750693d02369

Provenance: helper lemma. OP-4252, IN-2598. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

For real n≥4 and 8≤d≤n²−2 use A=(d+n−2)/(d+2n−2), B=n/(d+2n−2), b_j=(n+j)(d+n+j−3)/((d+2n+2j−2)(d+2n+2j−4)), u=b_(n+3) and D=(2n+4)(2n+3)/(2(d+4n+4))−n(n+1)/(d+2n−2). There are real 0<t<1 and 0<p<A satisfying (D−u+Bp−At)p=(1−t)(A(p+t)−tp) and (D−b₁+Bp−At)(A(p+t)−tp−b₁)+b₁b₂=(1−t)(D−b₁−u)p+b₀p². These are the two monic moment equations for the proposed finite rule.
-/

namespace FiniteMoment
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
def P (a e C t p : ℝ) := e*p^2 + (C+t*(1-t))*p-a*t*(1-t)
def J (a e k D b f u t p : ℝ) :=
  (D-b+e*p-a*t)*(a*(p+t)-t*p-b) + b*f - (1-t)*(D-b-u)*p - e*(a-k)*p^2
def L (a e k D b f u t p : ℝ) :=
  J a e k D b f u t p - (k-t)*P a e (D-a-u) t p

lemma branch (a e k D b f u : ℝ) (ha : 0<a) (he : 0<e) (hc : 0<D-a-u+e*a)
    (h00 : L a e k D b f u 0 0 < 0) (h0a : L a e k D b f u 0 a < 0)
    (h10 : 0 < L a e k D b f u 1 0) (h1a : 0 < L a e k D b f u 1 a) :
    ∃ t p : ℝ, 0<t ∧ t<1 ∧ 0<p ∧ p<a ∧ P a e (D-a-u) t p = 0 ∧ J a e k D b f u t p = 0 := by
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
  have neg : H 0 < 0 := by
    obtain ⟨l,u,_⟩ := rt 0 ⟨le_rfl,by norm_num⟩
    have eq := affine 0
    have v := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr u) h00)
      (mul_nonpos_of_nonneg_of_nonpos l h0a.le)
    rw [← eq] at v
    exact neg_of_mul_neg_right v ha.le
  have pos : 0 < H 1 := by
    obtain ⟨l,u,_⟩ := rt 1 ⟨by norm_num,le_rfl⟩
    have eq := affine 1
    have v := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr u) h10)
      (mul_nonneg l h1a.le)
    rw [← eq] at v
    exact pos_of_mul_pos_right v ha.le
  have cont : Continuous H := by
    unfold H L J P y r x
    fun_prop (disch := positivity)
  obtain ⟨t,ht,et⟩ := intermediate_value_Ioo zero_le_one cont.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (H 0) (H 1) from ⟨neg,pos⟩)
  obtain ⟨l,u,eq⟩ := rt t ⟨ht.1.le,ht.2.le⟩
  have nz : y t ≠ 0 := by
    intro e0
    rw [e0] at eq
    unfold P at eq
    have v := mul_pos (mul_pos ha ht.1) (sub_pos.mpr ht.2)
    linarith
  refine ⟨t,y t,ht.1,ht.2,lt_of_le_of_ne l (Ne.symm nz),u,eq,?_⟩
  unfold H L at et
  unfold C at eq
  rw [eq,mul_zero,sub_zero] at et
  exact et
end
end FiniteMoment

namespace FiniteMoment
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500
def F (n d : ℝ) := d^3*n+d^3-d^2*n^3+3*d^2*n^2-8*d^2-6*d*n^4-8*d*n^3-
  16*d*n^2-30*d*n-4*d-8*n^5-16*n^4+4*n^3+32*n^2+52*n+32
def G (n d : ℝ) := d^4-d^3*n^2+7*d^3*n-d^3-7*d^2*n^3+15*d^2*n^2-
  12*d^2*n-12*d^2-14*d*n^4+20*d*n^3-8*d*n^2-26*d*n+4*d-8*n^5+16*n^4+12*n^3+44*n+32

lemma neg {n d : ℝ} (hn : 4 ≤ n) (hd : 8 ≤ d) (hu : d ≤ n^2-2) : F n d < 0 ∧ G n d < 0 := by
  have np : 0 < n := by linarith
  have dp : 0 < d := by linarith
  have h : d ≤ n^2 := by linarith
  have j : 0 < 7*n-3 := by linarith
  have k : 0 < 12*n^2-26*n-6 := by nlinarith
  constructor
  · have l : 0 < 2*d*n^4+8*d*n^3+16*d*n^2+30*d*n+4*d+8*d^2 := by positivity
    have m : 0 < 8*n^5+16*n^4-4*n^3-32*n^2-52*n-32 := by
      obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
      ring_nf
      positivity
    unfold F
    linarith only [l,m,mul_le_mul_of_nonneg_left h (show 0 ≤ d^2*(n+1) by positivity),
        mul_le_mul_of_nonneg_left h (show 0 ≤ d*n^2 by positivity)]
  · have l : 0 < 2*d*n^4+6*d*n^3+14*d*n^2+(26*n-4)*d := by
      have : 0 < 26*n-4 := by linarith
      positivity
    have m : 0 < 8*n^5-16*n^4-12*n^3-44*n-32 := by
      obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hn
      ring_nf
      positivity
    unfold G
    linarith only [l,m,mul_le_mul_of_nonneg_left hu (show 0 ≤ d^3 by positivity),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ d^2*(7*n-3) by positivity),
      mul_le_mul_of_nonneg_left h (show 0 ≤ d*(12*n^2-26*n-6) by positivity)]

def a (n d : ℝ) := (d+n-2)/(d+2*n-2)
def e (n d : ℝ) := n/(d+2*n-2)
def k (n d : ℝ) := -(d-2)/((d+2*n-4)*(d+2*n-2))
def D (n d : ℝ) := (2*n+4)*(2*n+3)/(2*(d+4*n+4))-n*(n+1)/(d+2*n-2)
def b (n d : ℝ) := (n+1)*(d+n-2)/((d+2*n)*(d+2*n-2))
def f (n d : ℝ) := (n+2)*(d+n-1)/((d+2*n+2)*(d+2*n))
def u (n d : ℝ) := (2*n+3)*(d+2*n)/((d+4*n+4)*(d+4*n+2))

def lin (n d t p : ℝ) := L (a n d) (e n d) (k n d) (D n d) (b n d) (f n d) (u n d) t p

def scale (n d : ℝ) :=
  2*(d-2)*(d+n-2)*(d+2*n-1) / ((d+2*n-4)*(d+2*n-2)^3*(d+2*n+2)*(d+4*n+2)*(d+4*n+4))

variable {n d : ℝ} (hn : 4 ≤ n) (hd : 8 ≤ d)
include hn hd
lemma pos : 0 < scale n d := by
  unfold scale
  apply div_pos
  · repeat' first | apply mul_pos | linarith
  · have : 0 < d+2*n-2 := by linarith
    have d1 : 0 < d+2*n-4 := by linarith
    have d2 : 0 < d := by linarith
    have n1 : 0 < n := by linarith
    positivity

lemma disc : D n d - a n d - u n d + e n d*a n d =
    (d-2)*(d+2*n-1)*(n^2+2-d)/((d+2*n-2)^2*(d+4*n+2)) := by
  unfold D a u e
  field_simp (disch := (first | positivity | linarith))
  ring

lemma e00 : lin n d 0 0 =
    -(d-2)*(n+1)^2*(n+3)*(d+n-2)/((d+2*n-2)^2*(d+2*n+2)*(d+4*n+4)) := by
  unfold lin L J P
  simp only [zero_mul,mul_zero,add_zero,sub_zero,zero_pow (by decide : 2≠0)]
  unfold D b f
  field_simp (disch := (first | positivity | linarith))
  ring

lemma e10 : lin n d 1 0 =
    (d-2)*(d+n-2)*(d+n-1)*(n^2-1-d)/((d+2*n-2)^2*(d+2*n+2)*(d+4*n+4)) := by
  unfold lin L J P
  simp only [zero_mul,mul_zero,add_zero,sub_zero,zero_add,sub_self,mul_one,
    zero_pow (by decide : 2≠0)]
  unfold D b f a
  field_simp (disch := (first | positivity | linarith))
  ring

lemma e0a : lin n d 0 (a n d) = scale n d * F n d := by
  unfold lin L J P
  simp only [zero_mul,mul_zero,add_zero,sub_zero,one_mul,mul_one]
  unfold D a e k b f u scale F
  field_simp (disch := (first | positivity | linarith))
  ring

lemma e1a : lin n d 1 (a n d) = -(scale n d) * G n d := by
  unfold lin L J P
  simp only [zero_mul,mul_zero,add_zero,sub_zero,sub_self,one_mul,mul_one]
  unfold D a e k b f u scale G
  field_simp (disch := (first | positivity | linarith))
  ring
end
end FiniteMoment
open FiniteMoment hiding P b G D

theorem op4252_moment_branch (n d : ℝ) (hn : 4 ≤ n) (hd : 8 ≤ d) (hu : d ≤ n^2-2) :
    let A := (d+n-2)/(d+2*n-2)
    let B := n/(d+2*n-2)
    let D := (2*n+4)*(2*n+3)/(2*(d+4*n+4))-n*(n+1)/(d+2*n-2)
    let b₀ := n*(d+n-3)/((d+2*n-2)*(d+2*n-4))
    let b₁ := (n+1)*(d+n-2)/((d+2*n)*(d+2*n-2))
    let b₂ := (n+2)*(d+n-1)/((d+2*n+2)*(d+2*n))
    let u := (2*n+3)*(d+2*n)/((d+4*n+4)*(d+4*n+2))
    ∃ t p : ℝ, 0<t ∧ t<1 ∧ 0<p ∧ p<A ∧
      (D-u+B*p-A*t)*p = (1-t)*(A*(p+t)-t*p) ∧
      (D-b₁+B*p-A*t)*(A*(p+t)-t*p-b₁) + b₁*b₂ =
        (1-t)*(D-b₁-u)*p + b₀*p^2 := by
  intro A B D' b₀ b₁ b₂ u'
  have n0 : 0 < n := by linarith
  have d0 : 0 < d := by linarith
  have d2 : 0 < d-2 := by linarith
  have d3 : 0 < d+n-2 := by linarith
  have d4 : 0 < d+2*n-2 := by linarith
  have d5 : 0 < d+2*n-1 := by linarith
  have d6 : 0 < d+n-1 := by linarith
  have d7 : 0 < n^2+2-d := by linarith
  have d8 : 0 < n^2-1-d := by linarith
  have s0 : lin n d 0 0 < 0 := by
    rw [e00 hn hd,neg_mul,neg_mul,neg_mul,neg_div]
    exact neg_neg_of_pos (by positivity)
  have s1 : 0 < lin n d 1 0 := by rw [e10 hn hd]; positivity
  have sa : lin n d 0 (a n d) < 0 := by
    rw [e0a hn hd]; exact mul_neg_of_pos_of_neg (pos hn hd) (neg hn hd hu).1
  have sb : 0 < lin n d 1 (a n d) := by
    rw [e1a hn hd]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos (pos hn hd)) (neg hn hd hu).2
  have dc : 0 < FiniteMoment.D n d - a n d - u n d + e n d*a n d := by rw [disc hn hd]; positivity
  obtain ⟨t,p,tl,th,pl,ph,h₁,h₂⟩ :=
    branch (a n d) (e n d) (k n d) (FiniteMoment.D n d) (FiniteMoment.b n d) (f n d) (u n d)
      (div_pos d3 d4) (div_pos n0 d4) dc s0 sa s1 sb
  have B0 : e n d * (a n d - k n d) = b₀ := by
    unfold e a k b₀
    field_simp (disch := (first | positivity | linarith))
    ring
  refine ⟨t,p,tl,th,pl,ph,?_,?_⟩
  · change (FiniteMoment.D n d-u n d+e n d*p-a n d*t)*p=(1-t)*(a n d*(p+t)-t*p)
    unfold FiniteMoment.P at h₁
    linear_combination h₁
  · change (FiniteMoment.D n d-FiniteMoment.b n d+e n d*p-a n d*t)*(a n d*(p+t)-t*p-FiniteMoment.b n d)+FiniteMoment.b n d*f n d =
      (1-t)*(FiniteMoment.D n d-FiniteMoment.b n d-u n d)*p+b₀*p^2
    unfold J at h₂
    rw [B0] at h₂
    linarith
