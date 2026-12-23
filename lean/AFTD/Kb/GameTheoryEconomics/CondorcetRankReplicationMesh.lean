import AFTD.Prelude

/-!
# condorcet_rank_replication_mesh

Topic: social_choice   Node: e59b356c5879

Provenance: helper lemma. OP-4157, IN-2610. Testing uniform rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/diagonal_dual.md.

For an input bin i in the upper 51 percent of a uniform grid with 2000m bins, impose the conditional CDF bounds for two shared ranks before and after i, a diagonal loss f and a lower bound d on the unconditional mass after taking four copies. Then the conditional fourth-power increment is at most the table price at floor(i/m) times d, plus the bin width times the sum of 1.1 f and a tabulated charge times the redraw probability. The bounds on the CDF, diagonal, and mass are explicit real inequalities.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
namespace RankDual

def base (j : ℕ) := min 100000 (4*j^3*100000/2000^3)
def yy (j : ℕ) := 100000-(base j*2000/(2*(3*j-2000))+1)
def ee (j : ℕ) := min (100000-yy j) (2*j^2*(100000-yy j)/(2000*(3*j-2000)))
def gg (y : ℕ) := 100000^3+y*100000^2+y^2*100000+y^3
def ll (j : ℕ) :=
  min 100000 (ee j*(100000^2+2*yy j*100000+3*yy j^2)*100000/gg (yy j))
def rr (j : ℕ) := (4*100000^5*2000^2)/(j^2*(4*100000^4+base j*gg (yy j)))+1
def ss (j : ℕ) := Nat.sqrt ((j+1)^3*100000^2/2000^3)+1
def zz (j : ℕ) := rr j*ss j*gg (yy j)*base j*
  (2*(j+1)^2*1000*100000-918*ll j*2000^2)/(2*100000^6*1000*2000^2)+1

def acc (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => acc f k + f (1999-k)
def rest (f : ℕ → ℕ) (j : ℕ) := acc f (2000-j)

def Code (j b y e l r s z r' a : ℕ) : Prop :=
  0 < b ∧ b ≤ 100000 ∧ b*2000^3 ≤ 4*j^3*100000 ∧
  e+y ≤ 100000 ∧ l ≤ 100000 ∧
  2*100000*2000+6*y*j+b*2000 ≤ 6*j*100000+2*y*2000 ∧
  3*j*e*2000+2*j^2*y ≤ e*2000^2+2*j^2*100000 ∧
  l*gg y ≤ e*(100000^2+2*y*100000+3*y^2)*100000 ∧
  (j+1)^3*100000^2 ≤ s^2*2000^3 ∧
  4*100000^5*2000^2 ≤ r*j^2*(4*100000^4+b*gg y) ∧
  10*r*s*gg y ≤ 22*100000^5 ∧
  r*s*gg y*b*(2*(j+1)^2*1000*100000) ≤
    2*z*100000^6*1000*2000^2+r*s*gg y*b*918*l*2000^2 ∧
  r' ≤ r ∧ a ≤ 97074*2000 ∧
  1000*(2*j^2*(97074*2000)*a+(j+1)*2000^3*100000^2) ≤
    1000*j^2*((97074*2000)^2+a^2) + 499*2000^4*100000^2

instance codeDec (j b y e l r s z r' a : ℕ) : Decidable (Code j b y e l r s z r' a) := by
  unfold Code
  infer_instance

abbrev data (j : ℕ) := Code j (base j) (yy j) (ee j) (ll j) (rr j) (ss j)
  (zz j) (rr (j+1)) (rest rr j)

def check : ℕ → Bool
  | 0 => true
  | i+1 => check i && @decide (data (1999-i)) (codeDec _ _ _ _ _ _ _ _ _ _)

lemma all_ok (n : ℕ) (ok : check n=true) (i : ℕ) (hi : i<n) : data (1999-i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
    · exact of_decide_eq_true ok.2
    exact ih ok.1 l

lemma verified : check 1020=true := by decide +kernel
lemma redraw_cost : rest zz 980 ≤ 54372000 := by decide +kernel

noncomputable section
def scale (k : ℕ) : ℝ := k / 100000
def t (j : ℕ) : ℝ := j / 2000
def g (y : ℝ) := 1+y+y^2+y^3
def price (j : ℕ) := scale (rr j)
def rate (j : ℕ) := scale (zz j)
def integral (f : ℕ → ℕ) (j : ℕ) : ℝ := (rest f j:ℝ)/(100000*2000)

structure Checked (x v b y e l r s z r' a : ℝ) : Prop where
  bp : 0 < b
  bu : b ≤ 1
  raw : b ≤ 4*x^3
  ye : e+y ≤ 1
  lu : l ≤ 1
  gap : b ≤ 2*(3*x-1)*(1-y)
  tilt : e*(3*x-1) ≤ 2*x^2*(1-y)
  gain : l*g y ≤ e*(1+2*y+3*y^2)
  high : v^3 ≤ s^2
  major : 4 ≤ r*x^2*(4+b*g y)
  fee : r*s*g y ≤ 22/10
  error : r*s*g y*b*(2*v^2-918/1000*l) ≤ 2*z
  down : r' ≤ r
  enough : 0 ≤ 97074/100000-a
  target : 501/1000 ≤ 1-v+x^2*(97074/100000-a)^2

lemma convert_code (j b y e l r s z r' a : ℕ) (p : Code j b y e l r s z r' a) :
    Checked (t j) (t (j+1)) (scale b) (scale y) (scale e) (scale l)
      (scale r) (scale s) (scale z) (scale r') ((a:ℝ)/(100000*2000)) := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15⟩ := p
  unfold gg at p8 p10 p11 p12
  have c1 := Nat.cast_lt (α:=ℝ) |>.mpr p1
  have c2 := Nat.cast_le (α:=ℝ) |>.mpr p2
  have c3 := Nat.cast_le (α:=ℝ) |>.mpr p3
  have c4 := Nat.cast_le (α:=ℝ) |>.mpr p4
  have c5 := Nat.cast_le (α:=ℝ) |>.mpr p5
  have c6 := Nat.cast_le (α:=ℝ) |>.mpr p6
  have c7 := Nat.cast_le (α:=ℝ) |>.mpr p7
  have c8 := Nat.cast_le (α:=ℝ) |>.mpr p8
  have c9 := Nat.cast_le (α:=ℝ) |>.mpr p9
  have c10 := Nat.cast_le (α:=ℝ) |>.mpr p10
  have c11 := Nat.cast_le (α:=ℝ) |>.mpr p11
  have c12 := Nat.cast_le (α:=ℝ) |>.mpr p12
  have c13 := Nat.cast_le (α:=ℝ) |>.mpr p13
  have c14 := Nat.cast_le (α:=ℝ) |>.mpr p14
  have c15 := Nat.cast_le (α:=ℝ) |>.mpr p15
  unfold t scale
  push_cast at *
  constructor
  · linarith only [c1]
  · linarith only [c2]
  · linarith only [c3]
  · linarith only [c4]
  · linarith only [c5]
  · linarith only [c6]
  · linarith only [c7]
  · unfold g; linarith only [c8]
  · linarith only [c9]
  · unfold g; linarith only [c10]
  · unfold g; linarith only [c11]
  · unfold g; linarith only [c12]
  · linarith only [c13]
  · linarith only [c14]
  · linarith only [c15]

lemma mesh (j : ℕ) (a : 980 ≤ j) (b : j < 2000) :
    Checked (t j) (t (j+1)) (scale (base j)) (scale (yy j)) (scale (ee j))
      (scale (ll j)) (price j) (scale (ss j)) (rate j) (price (j+1)) (integral rr j) := by
  have ok := all_ok 1020 verified (1999-j) (by omega)
  rw [show 1999-(1999-j)=j by omega] at ok
  exact convert_code _ _ _ _ _ _ _ _ _ _ ok

end
end RankDual

open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 3200
namespace RankDual
noncomputable section

lemma coef (y e l ρ : ℝ) (hy : 0 ≤ y) (he : 0 ≤ e) (hp : 0 ≤ ρ)
    (hl : l*g y ≤ e*(1+2*y+3*y^2)) :
    (1+ρ*l)*g y ≤ g (y+ρ*e) := by
  unfold g at *
  have m : 0 ≤ (ρ*e)^2*(1+3*y) := by positivity
  have c : 0 ≤ (ρ*e)^3 := by positivity
  linarith only [m,c,mul_le_mul_of_nonneg_left hl hp]

lemma diff4 (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) : y^4-x^4 ≤ 4*y^3*(y-x) := by
  have hy := hx.trans h
  have h0 := sub_nonneg.mpr h
  have k : 0 ≤ (y-x)^2*(3*y^2+2*x*y+x^2) := by positivity
  linarith only [k]

lemma retain (a B d y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ B) (h : B ≤ a-d)
    (hd : 0 ≤ d) (hy : 0 ≤ y) (e : y*a ≤ a-d) :
    d*a^3*g y ≤ a^4-B^4 := by
  have z := hb.trans h
  have h1 := mul_le_mul_of_nonneg_left e (sq_nonneg a)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hy ha) e 2) ha
  have h3 := pow_le_pow_left₀ (mul_nonneg hy ha) e 3
  have h4 := pow_le_pow_left₀ hb h 4
  unfold g
  linarith only [h4,mul_le_mul_of_nonneg_left h1 hd,mul_le_mul_of_nonneg_left h2 hd,
    mul_le_mul_of_nonneg_left h3 hd]

variable {x v b y e l r s z r' p : ℝ}

lemma Checked.lower (H : Checked x v b y e l r s z r' p) (t a ρ : ℝ)
    (x0 : 0 < x) (xt : x ≤ t)
    (_hy : 0 ≤ y) (he : 0 ≤ e) (hp : 0 ≤ ρ) (hp' : ρ ≤ 1)
    (ha : (1-ρ)*((3*x-1)/(2*x))+ρ*x ≤ a) :
    (1-ρ)*b/(4*t) ≤ (1-(y+ρ*e))*a := by
  let L := (3*x-1)/(2*x)
  have gap : b ≤ 4*x*L*(1-y) := by
    have eq : 4*x*L=2*(3*x-1) := by
      unfold L
      field_simp
      <;> ring
    rw [eq]
    exact H.gap
  have tilt : e*L ≤ x*(1-y) := by
    unfold L
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2*x)).mpr
    linarith only [H.tilt]
  have pp := sub_nonneg.mpr hp'
  have t0 := x0.trans_le xt
  have ye := H.ye
  have rem : 0 ≤ 1-y-e := by linarith only [ye]
  have rem' : 0 ≤ 1-(y+ρ*e) := by linarith only [ye,mul_le_of_le_one_left he hp']
  have u : (1-ρ)*L*(1-y) ≤ (1-(y+ρ*e))*((1-ρ)*L+ρ*x) := by
    linarith only [mul_le_mul_of_nonneg_left tilt (mul_nonneg hp pp),
      mul_nonneg (mul_nonneg (sq_nonneg ρ) x0.le) rem]
  have left := (div_le_iff₀ (by positivity : 0 < 4*x)).mpr
    (show (1-ρ)*b ≤ (1-ρ)*L*(1-y)*(4*x) by
      linarith only [mul_le_mul_of_nonneg_left gap pp])
  refine le_trans (div_le_div_of_nonneg_left (mul_nonneg pp H.bp.le)
    (by positivity : 0 < 4*x) (by linarith : 4*x ≤ 4*t)) ?_
  exact left.trans (u.trans (mul_le_mul_of_nonneg_left ha rem'))

lemma Checked.diagonal (H : Checked x v b y e l r s z r' p) (t a B h ρ f : ℝ)
    (x0 : 0 < x) (xt : x ≤ t) (hy : 0 ≤ y) (he : 0 ≤ e) (hl : 0 ≤ l)
    (hp : 0 ≤ ρ) (hp' : ρ ≤ 1) (hh : 0 ≤ h)
    (ha : (1-ρ)*((3*x-1)/(2*x))+ρ*x ≤ a)
    (a0 : 0 ≤ a) (B0 : 0 ≤ B) (Ba : B ≤ a) (f0 : 0 ≤ f)
    (hd : (1-ρ)*(b-f)/(4*t) ≤ a-B) :
    h/2*(1-ρ)*(b-f)*a^3*(1+ρ*l)*g y ≤ ((t+h)^2-t^2)*(a^4-B^4) := by
  have t0 := x0.trans_le xt
  have pp := sub_nonneg.mpr hp'
  have yg : 0 ≤ g y := by unfold g; positivity
  have r1 := sub_nonneg.mpr (pow_le_pow_left₀ B0 Ba 4)
  have r2 : 2*h*t ≤ (t+h)^2-t^2 := by linarith only [sq_nonneg h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right r2 r1)
  rcases le_total b f with u|u
  · refine le_trans ?_ (mul_nonneg (by positivity : 0 ≤ 2*h*t) r1)
    have j : 0 ≤ h/2*(1-ρ)*(f-b)*a^3*(1+ρ*l)*g y := by
      have w := sub_nonneg.mpr u
      positivity
    linarith only [j]
  have w := sub_nonneg.mpr u
  let d := (1-ρ)*(b-f)/(4*t)
  have d0 : 0 ≤ d := by unfold d; positivity
  have dl : d ≤ (1-(y+ρ*e))*a := by
    refine le_trans ?_ (H.lower t a ρ x0 xt hy he hp hp' ha)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) pp) (by positivity)
  have old := retain a B d (y+ρ*e) a0 B0 (by unfold d; linarith) d0
    (by positivity) (by linarith only [dl])
  have gain := mul_le_mul_of_nonneg_left (coef y e l ρ hy he hp H.gain)
    (mul_nonneg d0 (pow_nonneg a0 3))
  have pay := mul_le_mul_of_nonneg_left (gain.trans old) (by positivity : 0 ≤ 2*h*t)
  refine le_trans (le_of_eq ?_) pay
  unfold d
  field_simp
  <;> ring

lemma Checked.charge (H : Checked x v b y e l r s z r' p)
    (h t a ρ f δ d : ℝ)
    (hh : 0 ≤ h) (x0 : 0 < x) (xt : x ≤ t) (tv : t ≤ v)
    (hy : 0 ≤ y) (hl : 0 ≤ l) (hr : 0 ≤ r) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (a0 : 0 ≤ a) (a1 : a^2 ≤ v) (hp : 0 ≤ ρ) (hp' : ρ ≤ 82/1000) (f0 : 0 ≤ f)
    (δ0 : 0 ≤ δ)
    (upper : t^2*δ ≤ 2*h*a^3*(1-ρ+2*t^2*ρ))
    (lower : t^2*δ + h/2*(1-ρ)*(b-f)*a^3*(1+ρ*l)*g y ≤ d) :
    δ ≤ r*d + h*(11/10*f+ρ*z) := by
  have t0 := x0.trans_le xt
  have v0 := t0.trans_le tv
  have b0 := H.bp
  have g0 : 0 ≤ g y := by unfold g; positivity
  have h1 := pow_le_pow_left₀ (sq_nonneg a) a1 3
  have h2 : a^3 ≤ s := by
    have h2 : (a^3)^2 ≤ s^2 := by linarith only [h1,H.high]
    nlinarith only [hs,h2,pow_nonneg a0 3]
  have u : r*a^3*g y ≤ r*s*g y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hr) g0
  have fee := mul_le_mul_of_nonneg_right (u.trans H.fee) f0
  have red : r*a^3*g y*b*(2*v^2-918/1000*l) ≤ 2*z := by
    rcases le_total 0 (2*v^2-918/1000*l) with le|le
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u b0.le) le).trans H.error
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) le).trans (by positivity)
  have maj : 4 ≤ r*t^2*(4+b*g y) :=
    H.major.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0.le xt 2) hr) (by positivity))
  have w : b*(1-ρ+2*t^2*ρ)-(1-ρ)*(b-f)*(1+ρ*l) ≤ f+ρ*b*(2*v^2-918/1000*l) := by
    have l1 := H.lu
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0.le tv 2) (mul_nonneg hp b0.le)
    have c := mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ ρ*b*l)
    have d := mul_nonneg (by positivity : 0 ≤ ρ*f) (sub_nonneg.mpr l1)
    linarith only [a,c,d,show 0 ≤ ρ^2*f*l by positivity]
  have j := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ r*a^3*g y)
  have k : r*a^3*g y*(b*(1-ρ+2*t^2*ρ)-(1-ρ)*(b-f)*(1+ρ*l)) ≤
      22/10*f+ρ*(2*z) := by
    linarith only [j,fee,mul_le_mul_of_nonneg_left red hp]
  linarith only [mul_le_mul_of_nonneg_left lower hr,
    mul_le_mul_of_nonneg_right maj δ0,
    mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ r*b*g y),
    mul_le_mul_of_nonneg_left k hh]

end
end RankDual

namespace RankDual

lemma scale_nn (i : ℕ) : 0 ≤ scale i := by unfold scale; positivity

lemma gate_mass (t h c a B b ρ f : ℝ)
    (ht : 0 < t) (hh : 0 < h) (ht' : h ≤ t)
    (hp' : ρ ≤ 1)
    (left : h*(b-f) ≤ c)
    (source : ((t+h)^4-t^4)*(a-B) ≥ (1-ρ)*(t+h)^2*c)
    (bound : B ≤ a) :
    (1-ρ)*(b-f)/(4*t) ≤ a-B := by
  rcases le_total b f with he|he
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp') (sub_nonpos.mpr he))
      (by positivity)) (sub_nonneg.mpr bound)
  have xx : 0 < (t+h)^4-t^4 :=
    sub_pos.mpr (pow_lt_pow_left₀ (by linarith) ht.le (by decide))
  have area : (t+h)^4-t^4 ≤ 4*t*(t+h)^2*h := by
    have r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le ht' 2) (sq_nonneg h)
    linarith only [r,show 0 ≤ t^2*h^2 by positivity]
  apply (div_le_iff₀ (by positivity : 0<4*t)).mpr
  apply le_of_mul_le_mul_left _ xx
  have q := mul_le_mul_of_nonneg_right area
    (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr he))
  have w := mul_le_mul_of_nonneg_left left
    (mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg (t+h)))
  linarith only [q,mul_le_mul_of_nonneg_left w ht.le,mul_le_mul_of_nonneg_left source ht.le]

lemma position (m i : ℕ) (h : ℝ) (hm : 0 < m) (hh : 0 < h) (mh : (m:ℝ)*h=1/2000) :
    t (i/m) ≤ (i:ℝ)*h ∧ ((i:ℝ)+1)*h ≤ t (i/m+1) := by
  have u : (i:ℝ) < ((↑(i/m):ℝ)+1)*m := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (i/m))
  have v : (↑(i/m):ℝ)*m ≤ i := by exact_mod_cast Nat.div_mul_le_self i m
  have w : (i:ℝ)+1 ≤ ((↑(i/m):ℝ)+1)*m := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (i/m))
  unfold t
  push_cast
  constructor
  · linarith only [mul_le_mul_of_nonneg_right v hh.le,congrArg (fun x : ℝ => (↑(i/m):ℝ)*x) mh]
  linarith only [mul_le_mul_of_nonneg_right w hh.le,congrArg (fun x : ℝ => ((↑(i/m):ℝ)+1)*x) mh]

lemma tilt_up (x u ρ : ℝ) (hx : 0 < x) (le : x ≤ u) (hp : 0 ≤ ρ) (hp' : ρ ≤ 1) :
    (1-ρ)*((3*x-1)/(2*x))+ρ*x ≤ (1-ρ)*((3*u-1)/(2*u))+ρ*u := by
  have hu := hx.trans_le le
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left le hp)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [le]

end RankDual
open RankDual

theorem condorcet_rank_replication_mesh (m i : ℕ) (h ρ a A B d c f : ℝ)
    (hm : 0 < m) (hh : 0 < h) (mh : (m:ℝ)*h=1/2000)
    (lo : 980*m ≤ i) (hi : i < 2000*m)
    (hp : 0 ≤ ρ) (hp' : ρ ≤ 82/1000) (hf : 0 ≤ f)
    (a0 : 0 ≤ a) (a1 : a ≤ A) (b0 : 0 ≤ B) (b1 : B ≤ A)
    (sq : A^2 ≤ ((i:ℝ)+1)*h)
    (tail : (1-ρ)*((3*((i:ℝ)*h)-1)/(2*((i:ℝ)*h)))+ρ*((i:ℝ)*h) ≤ A)
    (step : ((i:ℝ)*h)^2*(A-a) ≤ h*((1-ρ)/2+ρ*((i:ℝ)*h)^2))
    (loss : min h (((i:ℝ)*h+h)^4-((i:ℝ)*h)^4) - c ≤ h*f)
    (diag : (((i:ℝ)*h+h)^4-((i:ℝ)*h)^4)*(A-B) ≥ (1-ρ)*((i:ℝ)*h+h)^2*c)
    (mass : ((i:ℝ)*h)^2*(A^4-a^4) + (((i:ℝ)*h+h)^2-((i:ℝ)*h)^2)*(A^4-B^4) ≤ d) :
    A^4-a^4 ≤ RankDual.price (i/m)*d + h*(11/10*f+ρ*RankDual.rate (i/m)) := by
  have q := mesh (i/m) ((Nat.le_div_iff_mul_le hm).mpr lo)
    ((Nat.div_lt_iff_lt_mul hm).mpr hi)
  obtain ⟨le,up⟩ := position m i h hm hh mh
  have x0 : 0 < RankDual.t (i/m) := by
    have l := (Nat.le_div_iff_mul_le hm).mpr lo
    unfold RankDual.t
    have k : 0 < i/m := by omega
    positivity
  let t : ℝ := i*h
  have t0 : 0 < t := x0.trans_le le
  have ht : h ≤ t := by
    unfold t
    exact le_mul_of_one_le_left hh.le (by exact_mod_cast (show 1 ≤ i by omega))
  have hr : ρ ≤ 1 := by linarith only [hp']
  have old : h*scale (base (i/m)) ≤ min h ((t+h)^4-t^4) := by
    refine le_min (mul_le_of_le_one_right hh.le q.bu) ?_
    have bb := q.raw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0.le le 3) (by norm_num))
    change scale (base (i/m)) ≤ 4*t^3 at bb
    linarith only [mul_le_mul_of_nonneg_left bb hh.le,show 0 ≤ h^4 by positivity,
      show 0 ≤ t^2*h^2 by positivity,show 0 ≤ t*h^3 by positivity]
  have pay : h*(scale (base (i/m))-f) ≤ c := by
    change min h ((t+h)^4-t^4) - c ≤ h*f at loss
    linarith only [old,loss]
  have shift := gate_mass t h c A B (scale (base (i/m))) ρ f t0 hh ht hr
    pay diag b1
  have jump := q.diagonal t A B h ρ f x0 le (scale_nn _) (scale_nn _) (scale_nn _)
    hp hr hh.le ((tilt_up _ _ ρ x0 le hp hr).trans tail) (a0.trans a1) b0 b1 hf shift
  refine q.charge h t A ρ f (A^4-a^4) d hh.le x0 le (le_trans ?_ up)
    (scale_nn _) (scale_nn _) (scale_nn _) (scale_nn _) (scale_nn _)
    (a0.trans a1) (sq.trans up) hp hp' hf (sub_nonneg.mpr (pow_le_pow_left₀ a0 a1 4)) ?_
    ((add_le_add le_rfl jump).trans mass)
  · unfold t
    linarith
  have sqr := mul_le_mul_of_nonneg_left (diff4 a A a0 a1) (sq_nonneg t)
  change t^2*(A-a) ≤ h*((1-ρ)/2+ρ*t^2) at step
  have ap := a0.trans a1
  linarith only [sqr,mul_le_mul_of_nonneg_left step (pow_nonneg ap 3)]
