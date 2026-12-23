import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# condorcet_rank_high_saturation_obstruction

Topic: social_choice   Node: d4d796644115

Provenance: original. Related work: OP-4157, IN-2610. Testing uniform rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/saturated_diagonals.md.

Let n be positive with h=1/n at most one hundred-millionth. Take the maximum x of two shared independent uniform ranks from zero to n minus one. At a strict cutoff j, start with the conditional CDF equal to (jh) squared if x is below j and zero otherwise. Apply four transitions, each time after the first using the fourth power of the preceding output CDF as input. Every output is a nonnegative nondecreasing conditional CDF ending at one with unconditional mass h at each rank. For every input and output pair F,Y, write d for the unconditional mass of input bin i. Require that the increment of Y there given x, times the maximum of h and d, be at least h times the increment of F there given x, for every x and i. This holds for a uniformizing rank kernel filling each diagonal entry to capacity. At the cutoff floor(660n/1000) the probability that both shared ranks and two conditionally independent copies of the last output are below the cutoff, plus one minus the cutoff times h, is strictly less than one half.
-/

open Finset
set_option maxHeartbeats 6800000
set_option maxRecDepth 10000
namespace RankHigh
def K : ℕ := 100000000
def left (j : ℕ) := j*100000-1
def right (j : ℕ) := (j+1)*100000
def width (t s g : ℕ) := t^2*s + 2*t*g*K

structure Box where
  l : ℕ
  u : ℕ
  g : ℕ
  G : ℕ
abbrev Table := ℕ → Box
def initial (j : ℕ) : Box :=
  ⟨2*left j,2*right j,(left j)^2/K,(right j)^2/K+1⟩
def out (R : Table) (j : ℕ) : Box :=
  let t := left j
  let v := right j
  let r := R j
  ⟨r.l*K^3/max (K^3) (width v r.l r.G),r.u*K^3/max (K^3) (width t r.u r.g)+1,
   r.g*K^3/max (K^3) (width v r.u r.g),r.G*K^3/max (K^3) (width t r.l r.G)+1⟩

def acc (f : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | i+1 => acc f i + f (999-i)
def tail (f : ℕ → ℕ) (j : ℕ) := acc f (1000-j)
def L (R : Table) (j : ℕ) := tail (fun k => (out R k).l) j
def U (R : Table) (j : ℕ) := tail (fun k => (out R k).u) j
def bottom (R : Table) (j : ℕ) := K-(U R j*100001/K+1)
def top (R : Table) (j : ℕ) := K-L R (j+1)*99999/K
def shift (R : Table) (j : ℕ) := (out R j).u/K+1
def f (x y : ℕ) := (x+y)*(x^2+y^2)
def next (R : Table) (j : ℕ) : Box :=
  let a := bottom R j
  let c := top R j
  let b := out R j
  ⟨b.l*f a (a-shift R j)/K^3,b.u*f c c/K^3+1,
   b.g*f a (a-b.G)/K^3,b.G*f c (c-b.g)/K^3+1⟩

def Valid (r p s : Box) (t v a c z l u : ℕ) : Prop :=
  0 < r.l ∧ 0 < r.g ∧ K^3 ≤ width t r.l r.g ∧
  p.l*width v r.l r.G ≤ r.l*K^3 ∧ r.u*K^3 ≤ p.u*width t r.u r.g ∧
  p.g*width v r.u r.g ≤ r.g*K^3 ∧ r.G*K^3 ≤ p.G*width t r.l r.G ∧
  a*K+u*100001 ≤ K^2 ∧ K^2 ≤ c*K+l*99999 ∧ p.u ≤ z*K ∧
  z ≤ a ∧ p.G ≤ a ∧ p.g ≤ c ∧
  s.l*K^3 ≤ p.l*f a (a-z) ∧ p.u*f c c ≤ s.u*K^3 ∧
  s.g*K^3 ≤ p.g*f a (a-p.G) ∧ p.G*f c (c-p.g) ≤ s.G*K^3
instance validDec (r p s : Box) (t v a c z l u : ℕ) :
    Decidable (Valid r p s t v a c z l u) := by unfold Valid;infer_instance

def Bit (P : ℕ → Prop) [DecidablePred P] : ℕ → Bool
  | 0 => true
  | i+1 => Bit P i && decide (P (999-i))
lemma bit_ok {P : ℕ → Prop} [DecidablePred P] (n i : ℕ)
    (a : Bit P n=true) (b : i<n) : P (999-i) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [Bit,Bool.and_eq_true] at a
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with e|lt
    · subst i
      exact of_decide_eq_true a.2
    exact ih a.1 lt

lemma rows {P : ℕ → Prop} [DecidablePred P]
    (a : Bit P 340=true) (j : ℕ) (lo : 660 ≤ j) (hi : j<1000) : P j := by
  have d := bit_ok 340 (999-j) a (by omega)
  rwa [show 999-(999-j)=j by omega] at d

abbrev Sample (R : Table) (j : ℕ) := Valid (R j) (out R j) (next R j)
    (left j) (right j) (bottom R j) (top R j) (shift R j) (L R (j+1)) (U R j)
abbrev Final (R : Table) (j : ℕ) :=
  0 < (R j).l ∧ (out R j).l ≤ (R j).l ∧
  (out R j).l*width (right j) (R j).l (R j).G ≤ (R j).l*K^3

def sec := next initial
def third := next sec
def fourth := next third

lemma one : Bit (Sample initial) 340=true := by decide +kernel
lemma two : Bit (Sample sec) 340=true := by decide +kernel
lemma three : Bit (Sample third) 340=true := by decide +kernel
lemma four : Bit (Final fourth) 340=true := by decide +kernel
lemma count : 396*K^2 ≤ 1000*L fourth 660*99999 := by decide +kernel
end RankHigh

open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3400
namespace RankHigh
noncomputable section

def r (n : ℕ) : ℝ := (n:ℝ)/100000000
def wt (t s g : ℝ) := t^2*s+2*t*g
def cub (x y : ℝ) := (x+y)*(x^2+y^2)
def hiSum (R : Table) (j : ℕ) := r (U R j)*r 100001
def loSum (R : Table) (j : ℕ) := r (L R j)*r 99999

structure Fits (t v s S g G p q b B a c z l u x X d D : ℝ) : Prop where
  positive : 0 < s ∧ 0 < g
  full : 1 ≤ wt t s g
  cl : p*wt v s G ≤ s
  cu : S ≤ q*wt t S g
  gl : b*wt v S g ≤ g
  gu : G ≤ B*wt t s G
  low : a+u ≤ 1
  up : 1 ≤ c+l
  cut : q/100000000 ≤ z
  sm : z ≤ a
  bm : B ≤ a
  bc : b ≤ c
  step1 : x ≤ p*cub a (a-z)
  step2 : q*cub c c ≤ X
  step3 : d ≤ b*cub a (a-B)
  step4 : B*cub c (c-b) ≤ D

lemma nn (n : ℕ) : 0 ≤ r n := by unfold r; positivity

lemma read (m p s : Box) (t v a c z l u : ℕ) (q : Valid m p s t v a c z l u) :
    Fits (r t) (r v) (r m.l) (r m.u) (r m.g) (r m.G)
      (r p.l) (r p.u) (r p.g) (r p.G) (r a) (r c) (r z) (r l*r 99999) (r u*r 100001)
      (r s.l) (r s.u) (r s.g) (r s.G) := by
  obtain ⟨hs,hg,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := q
  unfold width at h1 h2 h3 h4 h5
  unfold f at h12 h13 h14 h15
  unfold K at h1 h2 h3 h4 h5 h6 h7 h8 h12 h13 h14 h15
  have a1 := Nat.cast_le (α:=ℝ) |>.mpr h1
  have a2 := Nat.cast_le (α:=ℝ) |>.mpr h2
  have a3 := Nat.cast_le (α:=ℝ) |>.mpr h3
  have a4 := Nat.cast_le (α:=ℝ) |>.mpr h4
  have a5 := Nat.cast_le (α:=ℝ) |>.mpr h5
  have a6 := Nat.cast_le (α:=ℝ) |>.mpr h6
  have a7 := Nat.cast_le (α:=ℝ) |>.mpr h7
  have a8 := Nat.cast_le (α:=ℝ) |>.mpr h8
  have a9 := Nat.cast_le (α:=ℝ) |>.mpr h9
  have a10 := Nat.cast_le (α:=ℝ) |>.mpr h10
  have a11 := Nat.cast_le (α:=ℝ) |>.mpr h11
  have a12 := Nat.cast_le (α:=ℝ) |>.mpr h12
  have a13 := Nat.cast_le (α:=ℝ) |>.mpr h13
  have a14 := Nat.cast_le (α:=ℝ) |>.mpr h14
  have a15 := Nat.cast_le (α:=ℝ) |>.mpr h15
  push_cast [Nat.cast_sub h9,Nat.cast_sub h10,Nat.cast_sub h11] at *
  unfold r
  push_cast
  constructor
  · constructor <;> positivity
  · unfold wt; linarith only [a1]
  · unfold wt; linarith only [a2]
  · unfold wt; linarith only [a3]
  · unfold wt; linarith only [a4]
  · unfold wt; linarith only [a5]
  · linarith only [a6]
  · linarith only [a7]
  · linarith only [a8]
  · linarith only [a9]
  · linarith only [a10]
  · linarith only [a11]
  · unfold cub;linarith only [a12]
  · unfold cub;linarith only [a13]
  · unfold cub;linarith only [a14]
  · unfold cub;linarith only [a15]

lemma read_final (R : Table) (j : ℕ) (q : Final R j) :
    0 < r (R j).l ∧ r (out R j).l ≤ r (R j).l ∧
      r (out R j).l*wt (r (right j)) (r (R j).l) (r (R j).G) ≤ r (R j).l := by
  obtain ⟨pos,l,b⟩ := q
  unfold width K at b
  have a := Nat.cast_le (α:=ℝ) |>.mpr l
  have k := Nat.cast_le (α:=ℝ) |>.mpr b
  push_cast at k
  unfold r wt
  refine ⟨by positivity,?_,?_⟩ <;> linarith only [a,k]

lemma final_cost : 396/1000 ≤ loSum fourth 660 := by
  have a := Nat.cast_le (α:=ℝ) |>.mpr count
  unfold K at a
  push_cast at a
  unfold loSum r
  push_cast
  linarith only [a]

lemma mono_wt {t s g u a b : ℝ} (t0 : 0 ≤ t) (s0 : 0 ≤ s) (g0 : 0 ≤ g)
    (tu : t ≤ u) (sa : s ≤ a) (gb : g ≤ b) : wt t s g ≤ wt u a b := by
  have u0 := t0.trans tu
  exact add_le_add (mul_le_mul (pow_le_pow_left₀ t0 tu 2) sa s0 (sq_nonneg u))
    (mul_le_mul (by linarith) gb g0 (by positivity))

lemma mono_cub {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (xa : x ≤ a) (yb : y ≤ b) : cub x y ≤ cub a b := by
  exact mul_le_mul (add_le_add xa yb)
    (add_le_add (pow_le_pow_left₀ hx xa 2) (pow_le_pow_left₀ hy yb 2))
    (by positivity) (add_nonneg (hx.trans xa) (hy.trans yb))

lemma cub_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ cub x y := by
  unfold cub
  positivity

lemma pow_cub (x y : ℝ) : x^4-y^4 = (x-y)*cub x y := by unfold cub;ring

end
end RankHigh

open Finset
set_option maxHeartbeats 2900000
namespace RankHigh
noncomputable section
def den (t h s g : ℝ) := t^2*s+(2*t+h)*g

lemma lower_ratio {v s G p t h C Z : ℝ}
    (v0 : 0 ≤ v) (s0 : 0 < s) (p0 : 0 ≤ p)
    (t0 : 0 ≤ t) (hh : 0 < h) (tv : t+h ≤ v)
    (sC : s ≤ C) (z0 : 0 ≤ Z) (zG : Z ≤ G)
    (est : p*wt v s G ≤ s) :
    p*den t h C Z ≤ C := by
  have c0 := s0.le.trans sC
  have vt : t ≤ v := by linarith only [tv,hh]
  have m := mono_wt t0 c0 z0 vt le_rfl zG
  have e : den t h C Z ≤ wt v C G := by
    unfold den wt
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 vt 2) c0,
      mul_le_mul (show 2*t+h ≤ 2*v by linarith only [tv,hh]) zG z0 (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left e p0) ?_
  apply le_of_mul_le_mul_left _ s0
  unfold wt at *
  linarith only [mul_le_mul_of_nonneg_left est c0,
    mul_le_mul_of_nonneg_left sC (by have := z0.trans zG; positivity : 0 ≤ p*2*v*G)]

lemma lower_atom {v S g b t h C Z : ℝ}
    (v0 : 0 ≤ v) (g0 : 0 < g) (b0 : 0 ≤ b)
    (t0 : 0 ≤ t) (hh : 0 < h) (tv : t+h ≤ v)
    (c0 : 0 ≤ C) (cS : C ≤ S) (gz : g ≤ Z)
    (est : b*wt v S g ≤ g) :
    b*den t h C Z ≤ Z := by
  have z0 := g0.le.trans gz
  have vt : t ≤ v := by linarith only [tv,hh]
  have e : den t h C Z ≤ wt v S Z := by
    unfold den wt
    linarith only [mul_le_mul (pow_le_pow_left₀ t0 vt 2) cS c0 (sq_nonneg v),
      mul_le_mul_of_nonneg_right (show 2*t+h ≤ 2*v by linarith only [tv,hh]) z0]
  refine le_trans (mul_le_mul_of_nonneg_left e b0) ?_
  apply le_of_mul_le_mul_left _ g0
  have s0 := c0.trans cS
  unfold wt at *
  linarith only [mul_le_mul_of_nonneg_left est z0,
    mul_le_mul_of_nonneg_left gz (by positivity : 0 ≤ b*v^2*S)]

lemma upper_ratio {T S g q t h C Z : ℝ}
    (T0 : 0 ≤ T) (S0 : 0 < S) (g0 : 0 ≤ g) (q0 : 0 ≤ q)
    (Tt : T ≤ t) (hh : 0 < h) (c0 : 0 ≤ C) (cS : C ≤ S) (gz : g ≤ Z)
    (est : S ≤ q*wt T S g) :
    C ≤ q*den t h C Z := by
  have z0 := g0.trans gz
  have e : wt T C g ≤ den t h C Z := by
    unfold den wt
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ T0 Tt 2) c0,
      mul_le_mul (show 2*T ≤ 2*t+h by linarith only [Tt,hh]) gz g0
        (by have := T0.trans Tt; positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e q0)
  apply le_of_mul_le_mul_left _ S0
  unfold wt at *
  linarith only [mul_le_mul_of_nonneg_left est c0,
    mul_le_mul_of_nonneg_left cS (by positivity : 0 ≤ q*2*T*g)]

lemma upper_atom {T s G B t h C Z : ℝ}
    (T0 : 0 ≤ T) (G0 : 0 < G) (s0 : 0 ≤ s) (B0 : 0 ≤ B)
    (Tt : T ≤ t) (hh : 0 < h) (z0 : 0 ≤ Z) (zG : Z ≤ G) (sc : s ≤ C)
    (est : G ≤ B*wt T s G) :
    Z ≤ B*den t h C Z := by
  have e : wt T s Z ≤ den t h C Z := by
    unfold den wt
    linarith only [mul_le_mul (pow_le_pow_left₀ T0 Tt 2) sc s0 (sq_nonneg t),
      mul_le_mul_of_nonneg_right (show 2*T ≤ 2*t+h by linarith only [Tt,hh]) z0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e B0)
  apply le_of_mul_le_mul_left _ G0
  unfold wt at *
  linarith only [mul_le_mul_of_nonneg_left est z0,
    mul_le_mul_of_nonneg_left zG (by positivity : 0 ≤ B*T^2*s)]

end
end RankHigh

open Finset
set_option maxHeartbeats 2500000
namespace RankHigh
noncomputable section

def cut (n j : ℕ) := j*n/1000
def point (h : ℝ) (i : ℕ) := (i:ℝ)*h

lemma cut_mono (n : ℕ) {i j : ℕ} (l : i ≤ j) : cut n i ≤ cut n j :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ l)

lemma cut_full (n : ℕ) : cut n 1000=n := by unfold cut; simp

lemma position (n : ℕ) (h : ℝ) (hh : 0 < h) (full : (n:ℝ)*h=1)
    (j : ℕ) :
    (j:ℝ)/1000-h ≤ point h (cut n j) ∧ point h (cut n j) ≤ (j:ℝ)/1000 := by
  have a : (↑(cut n j):ℝ)*1000 ≤ j*n := by
    exact_mod_cast Nat.div_mul_le_self (j*n) 1000
  have b : (j:ℝ)*n ≤ ((↑(cut n j):ℝ)+1)*1000 := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul (by decide : 0<1000)).mp
      (Nat.lt_succ_self (cut n j))).le
  unfold point
  constructor <;> linarith only [mul_le_mul_of_nonneg_right a hh.le,
    mul_le_mul_of_nonneg_right b hh.le,congrArg (fun u : ℝ => j*u) full]

lemma index_bounds {n j i : ℕ} {h : ℝ} (hh : 0<h) (full : (n:ℝ)*h=1)
    (hs : h ≤ 1/100000000) (lo : 660 ≤ j) (hi : j < 1000)
    (p : i ∈ Ico (cut n j) (cut n (j+1))) :
    i < n ∧ r (left j) ≤ point h i ∧ point h i+h ≤ r (right j) := by
  obtain ⟨a,b⟩ := mem_Ico.mp p
  have hn := cut_mono n (show j+1 ≤ 1000 from hi)
  rw [cut_full] at hn
  refine ⟨b.trans_le hn,?_,?_⟩
  · have l := (position n h hh full j).1
    have e := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr a) hh.le
    unfold r left point
    rw [Nat.cast_sub (by omega)]
    push_cast
    unfold point at l
    linarith only [e,l,hs]
  have u := (position n h hh full (j+1)).2
  have e := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
    (show i+1 ≤ cut n (j+1) from b)) hh.le
  unfold point at u
  unfold point r right
  push_cast at e u ⊢
  linarith only [e,u]

lemma piece (n j : ℕ) (h : ℝ) (hh : 0<h) (full : (n:ℝ)*h=1)
    (hs : h ≤ 1/100000000) :
    r 99999 ≤ (↑(Ico (cut n j) (cut n (j+1))).card:ℝ)*h ∧
    (↑(Ico (cut n j) (cut n (j+1))).card:ℝ)*h ≤ r 100001 := by
  rw [Nat.card_Ico,Nat.cast_sub (cut_mono _ (Nat.le_succ _))]
  obtain ⟨a,b⟩ := position n h hh full j
  obtain ⟨c,d⟩ := position n h hh full (j+1)
  unfold point at a b c d
  unfold r
  push_cast at c d ⊢
  constructor <;> linarith only [a,b,c,d,hs]

lemma add_tail (f : ℕ → ℕ) {j : ℕ} (hj : j<1000) :
    r (tail f j) = r (tail f (j+1))+r (f j) := by
  unfold tail
  rw [show 1000-j=1000-(j+1)+1 by omega,acc,show 999-(1000-(j+1))=j by omega]
  unfold r
  push_cast
  ring

lemma lower_tail {n : ℕ} {h : ℝ} (hh : 0<h) (full : (n:ℝ)*h=1)
    (hs : h ≤ 1/100000000) (R : Table) (j : ℕ) (hi : j ≤ 1000) (p : ℕ → ℝ)
    (rates : ∀ k, j ≤ k → k < 1000 → ∀ i ∈ Ico (cut n k) (cut n (k+1)),
      r (out R k).l*h ≤ p i) :
    loSum R j ≤ ∑ i ∈ Ico (cut n j) n, p i := by
  induction hi using Nat.decreasingInduction with
  | self => simp [cut_full,loSum,L,tail,acc,r]
  | of_succ j hj ih =>
    have jm := cut_mono n hj
    rw [cut_full] at jm
    rw [← sum_Ico_consecutive _ (cut_mono n (Nat.le_succ j)) jm]
    have a := sum_le_sum (rates j le_rfl hj)
    rw [sum_const,nsmul_eq_mul] at a
    have b := ih fun k l u => rates k (by omega) u
    have c := mul_le_mul_of_nonneg_left (piece n j h hh full hs).1 (nn (out R j).l)
    unfold loSum L at *
    rw [add_tail _ hj]
    linarith only [a,b,c]

lemma upper_tail {n : ℕ} {h : ℝ} (hh : 0<h) (full : (n:ℝ)*h=1)
    (hs : h ≤ 1/100000000) (R : Table) (j : ℕ) (hi : j ≤ 1000) (p : ℕ → ℝ)
    (rates : ∀ k, j ≤ k → k < 1000 → ∀ i ∈ Ico (cut n k) (cut n (k+1)),
      p i ≤ r (out R k).u*h) :
    (∑ i ∈ Ico (cut n j) n, p i) ≤ hiSum R j := by
  induction hi using Nat.decreasingInduction with
  | self => simp [cut_full,hiSum,U,tail,acc,r]
  | of_succ j hj ih =>
    have jm := cut_mono n hj
    rw [cut_full] at jm
    rw [← sum_Ico_consecutive _ (cut_mono n (Nat.le_succ j)) jm]
    have a := sum_le_sum (rates j le_rfl hj)
    rw [sum_const,nsmul_eq_mul] at a
    have b := ih fun k l u => rates k (by omega) u
    have c := mul_le_mul_of_nonneg_left (piece n j h hh full hs).2 (nn (out R j).u)
    unfold hiSum U at *
    rw [add_tail _ hj]
    linarith only [a,b,c]

end
end RankHigh

open Finset
set_option maxHeartbeats 3200000
namespace RankHigh
noncomputable section

abbrev Profile := ℕ → ℕ → ℝ
def prob (h : ℝ) (x : ℕ) := point h (x+1)^2-point h x^2
def delta (A : Profile) (x i : ℕ) := A x (i+1)-A x i
def mass (n : ℕ) (h : ℝ) (A : Profile) (i : ℕ) :=
  ∑ x ∈ range n, prob h x*delta A x i
def power (A : Profile) : Profile := fun x i => (A x i)^4
def start (h : ℝ) : Profile := fun x i => if x < i then point h i^2 else 0

structure Saturates (n : ℕ) (h : ℝ) (A Y : Profile) : Prop where
  pos : ∀ x<n, ∀ j ≤ n, 0 ≤ Y x j
  mono : ∀ x<n, ∀ i<n, 0 ≤ delta Y x i
  full : ∀ x<n, Y x n=1
  uniform : ∀ i<n, mass n h Y i = h
  keep : ∀ i<n, ∀ x<n, h*delta A x i ≤ max h (mass n h A i)*delta Y x i

lemma point_step (h : ℝ) (i : ℕ) : point h (i+1)=point h i+h := by
  simp [point,add_mul]
lemma point_nn {h : ℝ} (hh : 0 < h) (i : ℕ) : 0 ≤ point h i := by
  unfold point
  positivity
lemma prob_pos {h : ℝ} (hh : 0<h) (x : ℕ) : 0 < prob h x := by
  rw [prob,point_step]
  linarith only [mul_nonneg (point_nn hh x) hh.le,pow_pos hh 2]
lemma total (h : ℝ) (n : ℕ) : ∑ i ∈ range n, prob h i = point h n^2 := by
  unfold prob
  rw [sum_range_sub (fun i => point h i^2)]
  simp [point]

lemma exact_copy {n i : ℕ} {h : ℝ} {A Y : Profile} (hh : 0 < h)
    (sat : Saturates n h A Y) (inn : i < n) (high : h ≤ mass n h A i)
    (x : ℕ) (xn : x<n) : h*delta A x i = mass n h A i * delta Y x i := by
  have each (y : ℕ) (yn : y<n) : h*delta A y i ≤ mass n h A i * delta Y y i := by
    simpa only [max_eq_right high] using sat.keep i inn y yn
  refine le_antisymm (each x xn) (le_of_not_gt fun l => ?_)
  let f := fun y => prob h y*(h*delta A y i)
  let g := fun y => prob h y*(mass n h A i*delta Y y i)
  have lt : ∑ y ∈ range n, f y < ∑ y ∈ range n, g y :=
    sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left (each y (mem_range.mp hy))
      (prob_pos hh y).le) ⟨x,mem_range.mpr xn,mul_lt_mul_of_pos_left l (prob_pos hh x)⟩
  have e : ∑ y ∈ range n, f y = h*mass n h A i := by
    rw [mass,mul_sum]
    exact sum_congr rfl fun y _ => by unfold f;ring
  have b : ∑ y ∈ range n, g y = mass n h A i*mass n h Y i := by
    conv_rhs => rhs;unfold mass
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by unfold g;ring
  rw [e,b,sat.uniform i inn,mul_comm h] at lt
  exact lt_irrefl _ lt

def matchesRow (n i : ℕ) (h : ℝ) (A : Profile) (s g : ℝ) : Prop :=
  ∀ x<n, delta A x i = (if x < i then h*s else if x=i then g else 0)

def InBox (n : ℕ) (h : ℝ) (A : Profile) (i : ℕ) (p : Box) : Prop :=
  ∃ s g : ℝ, matchesRow n i h A s g ∧ r p.l ≤ s ∧ s ≤ r p.u ∧ r p.g ≤ g ∧ g ≤ r p.G

def Covered (n : ℕ) (h : ℝ) (A : Profile) (R : Table) : Prop :=
  ∀ j, 660 ≤ j → j < 1000 → ∀ i ∈ Ico (cut n j) (cut n (j+1)), InBox n h A i (R j)

lemma mass_eq {n i : ℕ} {h s g : ℝ} {A : Profile}
    (inn : i<n) (row : matchesRow n i h A s g) :
    mass n h A i = h*den (point h i) h s g := by
  have a : (∑ x ∈ range i, prob h x*delta A x i) = point h i^2*(h*s) := by
    rw [← total,Finset.sum_mul]
    exact sum_congr rfl fun x hx => by
      rw [row x ((mem_range.mp hx).trans inn),if_pos (mem_range.mp hx)]
  unfold mass
  rw [← sum_range_add_sum_Ico _ (show i+1 ≤ n from inn)]
  rw [sum_eq_zero (s:=Ico (i+1) n) (fun x hx => by
    obtain ⟨u,v⟩ := mem_Ico.mp hx
    rw [row x v,if_neg (by omega),if_neg (by omega),mul_zero])]
  rw [sum_range_succ,a,row i inn,if_neg (by omega),if_pos rfl,prob,point_step]
  unfold den
  ring

lemma begin_rows {n : ℕ} {h : ℝ} (hh : 0<h) (full : (n:ℝ)*h=1)
    (hs : h ≤ 1/100000000) : Covered n h (start h) initial := by
  intro j lo hi i p
  obtain ⟨_,l,v⟩ := index_bounds hh full hs lo hi p
  have lo0 := nn (left j)
  have ti := point_nn hh i
  refine ⟨2*point h i+h,(point h i+h)^2,?_,?_,?_,?_,?_⟩
  · intro x _
    unfold delta start
    rw [point_step]
    split_ifs <;> first | ring1 | omega
  · unfold initial r
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    unfold r at l
    linarith
  · unfold initial r
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    unfold r at v
    linarith
  · refine le_trans ?_ (pow_le_pow_left₀ lo0 (l.trans (by linarith : point h i ≤ point h i+h)) 2)
    have q := Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_mul_le_self ((left j)^2) K)
    unfold initial r K
    unfold K at q
    push_cast at q
    linarith only [q]
  refine le_trans (pow_le_pow_left₀ (by positivity) v 2) ?_
  have z : 0 < K := by decide
  have q := Nat.cast_le (α:=ℝ) |>.mpr (((Nat.div_lt_iff_lt_mul z).mp
    (Nat.lt_succ_self ((right j)^2/K))).le)
  unfold initial r K
  unfold K at q
  push_cast at q ⊢
  linarith only [q]

end
end RankHigh

open Finset
set_option maxHeartbeats 3800000
namespace RankHigh
noncomputable section
variable {n : ℕ} {h : ℝ} {A Y : Profile} {R : Table}

lemma scaled (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (before : Covered n h A R) (sat : Saturates n h A Y) (table : Bit (Sample R) 340=true) :
    Covered n h Y (out R) := by
  intro j lo hi i p
  obtain ⟨inn,l,v⟩ := index_bounds hh full hs lo hi p
  obtain ⟨s,g,row,ls,su,bg,gb⟩ := before j lo hi i p
  have cert := read _ _ _ _ _ _ _ _ _ _ (rows table j lo hi)
  obtain ⟨l0,b0⟩ := cert.positive
  have s0 := l0.trans_le ls
  have g0 := b0.trans_le bg
  have t0 := nn (left j)
  have t1 := point_nn hh i
  let d := den (point h i) h s g
  have big : 1 ≤ d := by
    refine cert.full.trans ((mono_wt t0 l0.le b0.le l ls bg).trans ?_)
    unfold d den wt
    linarith only [mul_nonneg hh.le g0.le]
  have pos : 0 < d := by linarith
  have eq : mass n h A i = h*d := mass_eq inn row
  have high : h ≤ mass n h A i := eq.symm ▸ le_mul_of_one_le_right hh.le big
  refine ⟨s/d,g/d,?_,?_,?_,?_,?_⟩
  · intro x xn
    have e := exact_copy hh sat inn high x xn
    rw [row x xn,eq] at e
    have w := (mul_left_cancel₀ hh.ne' (show h*(if x < i then h*s else if x=i then g else 0) =
        h*(d*delta Y x i) by rw [← mul_assoc]; exact e))
    split_ifs at w ⊢
    · field_simp;linarith only [w]
    · field_simp;linarith only [w]
    exact (mul_eq_zero.mp w.symm).resolve_left pos.ne'
  · exact (le_div_iff₀ pos).mpr (lower_ratio (nn _) l0 (nn _) t1 hh v ls g0.le gb cert.cl)
  · exact (div_le_iff₀ pos).mpr (upper_ratio t0 (s0.trans_le su) b0.le (nn _) l hh s0.le su bg cert.cu)
  · exact (le_div_iff₀ pos).mpr (lower_atom (nn _) b0 (nn _) t1 hh v s0.le su bg cert.gl)
  exact (div_le_iff₀ pos).mpr (upper_atom t0 (g0.trans_le gb) l0.le (nn _) l hh g0.le gb ls cert.gu)

lemma inside {j i : ℕ} (jl : j ≤ 1000) (a : cut n j ≤ i) (b : i<n) :
    ∃ k, j ≤ k ∧ k<1000 ∧ i ∈ Ico (cut n k) (cut n (k+1)) := by
  induction jl using Nat.decreasingInduction with
  | self => rw [cut_full] at a;omega
  | of_succ j hj ih =>
    rcases lt_or_ge i (cut n (j+1)) with l|l
    · exact ⟨j,le_rfl,hj,mem_Ico.mpr ⟨a,l⟩⟩
    obtain ⟨k,u,v,p⟩ := ih l
    exact ⟨k,by omega,v,p⟩

lemma tail_eq (sat : Saturates n h A Y) {i x : ℕ} (inn : i ≤ n) (xn : x<n) :
    ∑ k ∈ Ico i n, delta Y x k = 1-Y x i := by
  rw [sum_Ico_eq_sub _ inn]
  unfold delta
  rw [sum_range_sub (Y x),sum_range_sub (Y x),sat.full x xn]
  ring

lemma high_equal (after : Covered n h Y (out R)) (sat : Saturates n h A Y)
    {j i x : ℕ} (lo : 660 ≤ j) (hi : j<1000) (ii : cut n j ≤ i) (inn : i<n) (xi : x ≤ i) :
    Y x (i+1) = Y 0 (i+1) := by
  have xn := xi.trans_lt inn
  have yn : 0 < n := by omega
  have su : (∑ k ∈ Ico (i+1) n, delta Y x k) =
      ∑ k ∈ Ico (i+1) n, delta Y 0 k := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨a,b⟩ := mem_Ico.mp hk
    obtain ⟨z,u,v,p⟩ := inside hi.le (ii.trans (by omega : i ≤ k)) b
    obtain ⟨s,g,row,_⟩ := after z (lo.trans u) v k p
    rw [row x xn,if_pos (by omega),row 0 yn,if_pos (by omega)]
  rw [tail_eq sat inn xn,tail_eq sat inn yn] at su
  linarith only [su]

lemma limits (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (sat : Saturates n h A Y) (after : Covered n h Y (out R))
    {i j : ℕ} (lo : 660 ≤ j) (hi : j < 1000) (p : i ∈ Ico (cut n j) (cut n (j+1))) :
    1-hiSum R j ≤ Y 0 (i+1) ∧ Y 0 (i+1) ≤ 1-loSum R (j+1) := by
  obtain ⟨inn,l,_⟩ := index_bounds hh full hs lo hi p
  have yn : 0 < n := by omega
  have band (k : ℕ) (lk : j ≤ k) (hk : k < 1000) (z : ℕ)
      (e : z ∈ Ico (cut n k) (cut n (k+1))) :
      r (out R k).l*h ≤ delta Y 0 z ∧ delta Y 0 z ≤ r (out R k).u*h := by
    have t := lo.trans lk
    have m := (index_bounds hh full hs t hk e).2.1
    have u : 0 < z := by
      by_contra! v
      have r0 : 0 < left k := by unfold left;omega
      have a : 0 < r (left k) := by unfold r;positivity
      simp [point,show z=0 by omega] at m
      exact a.not_ge m
    obtain ⟨s,g,row,a,b,_⟩ := after k t hk z e
    rw [row 0 yn,if_pos u,mul_comm h]
    exact ⟨mul_le_mul_of_nonneg_right a hh.le,mul_le_mul_of_nonneg_right b hh.le⟩
  have up := upper_tail hh full hs R j hi.le (delta Y 0)
    (fun k lk hk z e => (band k lk hk z e).2)
  have dn := lower_tail hh full hs R (j+1) hi (delta Y 0)
    (fun k lk hk z e => (band k (by omega) hk z e).1)
  have sub (a b : ℕ) (ab : a ≤ b) :
      (∑ k ∈ Ico b n, delta Y 0 k) ≤ ∑ k ∈ Ico a n, delta Y 0 k :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ab le_rfl)
      fun k hk _ => sat.mono 0 yn k (mem_Ico.mp hk).2
  have g := sub (cut n j) (i+1) (le_trans (mem_Ico.mp p).1 (Nat.le_succ i))
  have z := sub (i+1) (cut n (j+1)) (mem_Ico.mp p).2
  rw [tail_eq sat inn yn] at g z
  constructor <;> linarith only [up,dn,g,z]

end
end RankHigh

open Finset
set_option maxHeartbeats 3600000
namespace RankHigh
noncomputable section
variable {n : ℕ} {h : ℝ} {A Y : Profile} {R : Table}

lemma power_rows (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (before : Covered n h A R) (sat : Saturates n h A Y) (table : Bit (Sample R) 340=true) :
    Covered n h (power Y) (next R) := by
  have after := scaled hh full hs before sat table
  intro j lo hi i p
  obtain ⟨inn,_,_⟩ := index_bounds hh full hs lo hi p
  obtain ⟨s,g,row,ls,su,bg,gb⟩ := after j lo hi i p
  have cert := read _ _ _ _ _ _ _ _ _ _ (rows table j lo hi)
  obtain ⟨low,up⟩ := limits hh full hs sat after lo hi p
  let y := Y 0 (i+1)
  have ay : r (bottom R j) ≤ y := by
    change 1-r (U R j)*r 100001 ≤ y at low
    linarith only [low,cert.low]
  have yc : y ≤ r (top R j) := by
    change y ≤ 1-r (L R (j+1))*r 99999 at up
    linarith only [up,cert.up]
  have y0 := (nn _).trans ay
  have s0 := (nn _).trans ls
  have g0 := (nn _).trans bg
  have l0 := nn (bottom R j)
  have l1 := sub_nonneg.mpr cert.sm
  have l2 := sub_nonneg.mpr cert.bm
  have v : h*s ≤ r (shift R j) := le_trans (mul_le_mul hs su s0 (by norm_num))
    (by linarith only [cert.cut])
  have l3 := sub_le_sub ay v
  have l4 := sub_le_sub ay gb
  have u1 : y-h*s ≤ r (top R j) := le_trans (sub_le_self _ (mul_nonneg hh.le s0)) yc
  have u2 := sub_le_sub yc bg
  refine ⟨s*cub y (y-h*s),g*cub y (y-g),?_,?_,?_,?_,?_⟩
  · intro x xn
    have a := row x xn
    unfold delta at a
    unfold delta power
    split_ifs at a ⊢ with l e
    · have t := high_equal after sat lo hi (mem_Ico.mp p).1 inn (le_of_lt l)
      change Y x (i+1)=y at t
      rw [pow_cub,a,t,show Y x i=y-h*s by linarith only [a,t]]
      ring
    · have t := high_equal after sat lo hi (mem_Ico.mp p).1 inn (le_of_eq e)
      change Y x (i+1)=y at t
      rw [pow_cub,a,t,show Y x i=y-g by linarith only [a,t]]
    rw [pow_cub,a,zero_mul]
  · exact cert.step1.trans (mul_le_mul ls (mono_cub l0 l1 ay l3) (cub_pos l0 l1) s0)
  · exact le_trans (mul_le_mul su (mono_cub y0 (l1.trans l3) yc u1)
      (cub_pos y0 (l1.trans l3)) (nn _)) cert.step2
  · exact cert.step3.trans (mul_le_mul bg (mono_cub l0 l2 ay l4) (cub_pos l0 l2) g0)
  exact le_trans (mul_le_mul gb (mono_cub y0 (l2.trans l4) yc u2)
      (cub_pos y0 (l2.trans l4)) (nn _)) cert.step4

lemma last_bound (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (before : Covered n h A fourth) (sat : Saturates n h A Y) (x : ℕ) (xl : x < cut n 660) :
    Y x (cut n 660) ≤ 604/1000 := by
  have tn := cut_mono n (show 660 ≤ 1000 by decide)
  rw [cut_full] at tn
  have xn := xl.trans_le tn
  have claim (j : ℕ) (lo : 660 ≤ j) (hi : j<1000) (i : ℕ)
      (p : i ∈ Ico (cut n j) (cut n (j+1))) :
      r (out fourth j).l * h ≤ delta Y x i := by
    obtain ⟨inn,l,v⟩ := index_bounds hh full hs lo hi p
    obtain ⟨s,g,row,ls,su,bg,gb⟩ := before j lo hi i p
    obtain ⟨l0,pu,e⟩ := read_final fourth j (rows four j lo hi)
    have ip := xl.trans_le ((cut_mono n lo).trans (mem_Ico.mp p).1)
    have a := sat.keep i inn x xn
    rw [row x xn,if_pos ip,mass_eq inn row] at a
    have den1 := lower_ratio (nn _) l0 (nn _) (point_nn hh i) hh v ls ((nn _).trans bg) gb e
    have pos : 0 < max h (h*den (point h i) h s g) := hh.trans_le (le_max_left _ _)
    apply le_of_mul_le_mul_left _ pos
    refine le_trans ?_ a
    rw [max_mul_of_nonneg _ _ (mul_nonneg (nn _) hh.le)]
    exact max_le
      (by linarith only [mul_le_mul_of_nonneg_right (pu.trans ls) (sq_nonneg h)])
      (by linarith only [mul_le_mul_of_nonneg_right den1 (sq_nonneg h)])
  have m := final_cost.trans (lower_tail hh full hs fourth 660 (by decide) (delta Y x) claim)
  rw [tail_eq sat tn xn] at m
  linarith only [m]

def joint (n : ℕ) (h : ℝ) (Y : Profile) :=
  (∑ x ∈ range (cut n 660), prob h x*(Y x (cut n 660))^2) + (1-point h (cut n 660))
end
end RankHigh

open RankHigh

theorem condorcet_rank_high_saturation_obstruction (n : ℕ) (h : ℝ)
    (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (A B C D : RankHigh.Profile)
    (a : RankHigh.Saturates n h (RankHigh.start h) A)
    (b : RankHigh.Saturates n h (RankHigh.power A) B)
    (c : RankHigh.Saturates n h (RankHigh.power B) C)
    (d : RankHigh.Saturates n h (RankHigh.power C) D) :
    RankHigh.joint n h D < 1/2 := by
  have u := power_rows hh full hs (begin_rows hh full hs) a one
  have v := power_rows hh full hs u b two
  have w := power_rows hh full hs v c three
  have tn := cut_mono n (show 660 ≤ 1000 by decide)
  rw [cut_full] at tn
  have sum : (∑ x ∈ range (cut n 660), prob h x*(D x (cut n 660))^2) ≤
      point h (cut n 660)^2*(604/1000)^2 := by
    rw [← total,Finset.sum_mul]
    refine sum_le_sum fun x hx => ?_
    have xl := mem_range.mp hx
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (d.pos x (xl.trans_le tn) _ tn)
      (last_bound hh full hs w d x xl) 2) (prob_pos hh x).le
  obtain ⟨lo,hi⟩ := position n h hh full 660
  push_cast at lo hi
  unfold joint
  linarith only [sum,lo,hs,pow_le_pow_left₀ (point_nn hh _) hi 2]
