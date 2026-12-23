import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankRedrawExcess
import AFTD.Kb.GameTheoryEconomics.CondorcetRankHighSaturationObstruction
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# condorcet_rank_redraw_grid

Topic: social_choice   Node: 79b9ea851e85

Provenance: helper lemma. OP-4157, IN-2610. Testing uniform rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/fixed_redraw.md.

Every real rate between 0 and .0487 belongs to a closed interval whose endpoints are integer multiples of one hundred-millionth, with endpoints between zero and one, satisfying RankCold.Check. This integer test checks full input bins in the first three stages on 340 upper blocks, bounds the fourth-stage tail and tests a mixed price strictly below half.
-/

open Finset RankHigh
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
namespace RankCold

structure Row where
  box : RankHigh.Box
  fee : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  u : ℕ
  v : ℕ
  w : ℕ

abbrev Grid := ℕ → Row

def startRow (j : ℕ) : Row := ⟨RankHigh.initial j,0,0,0,0,0,0,0⟩

def part (F : ℕ → ℕ) (i : ℕ) := RankHigh.tail (fun k => 2*RankHigh.right k*F k) i
def totalFee (R : Grid) (i : ℕ) :=
  part (fun k => (R k).u) i * (R i).a +
  part (fun k => (R k).v) i * (R i).b +
  part (fun k => (R k).w) i * (R i).c
def upperFee (R : Grid) (i : ℕ) := totalFee R i *100001/RankHigh.K^3+1

def widthE (t l g e : ℕ) := RankHigh.width t l g + e*RankHigh.K^2
def minD (R : Grid) (i : ℕ) :=
  widthE (RankHigh.left i) (R i).box.l (R i).box.g (R i).fee

def raw (R : Grid) (i : ℕ) : RankHigh.Box :=
  let t := RankHigh.left i
  let v := RankHigh.right i
  let z := (R i).box
  let e := (R i).fee
  let E := upperFee R i
  ⟨z.l*RankHigh.K^3/max (RankHigh.K^3) (widthE v z.l z.G E),z.u*RankHigh.K^3/max (RankHigh.K^3) (widthE t z.u z.g e)+1,
   z.g*RankHigh.K^3/max (RankHigh.K^3) (widthE v z.u z.g E),z.G*RankHigh.K^3/max (RankHigh.K^3) (widthE t z.l z.G e)+1⟩

def blend (x l : ℕ) := l*RankHigh.K+(RankHigh.K-l)*x
def post (l u : ℕ) (R : Grid) (i : ℕ) : RankHigh.Box :=
  let z := raw R i
  ⟨min (blend z.l l) (blend z.l u)/RankHigh.K,max (blend z.u l) (blend z.u u)/RankHigh.K+1,
    (RankHigh.K-u)*z.g/RankHigh.K,(RankHigh.K-l)*z.G/RankHigh.K+2⟩

def loT (l u : ℕ) (R : Grid) := RankHigh.tail (fun i => (post l u R i).l)
def hiT (l u : ℕ) (R : Grid) := RankHigh.tail (fun i => (post l u R i).u)
def bot (l u : ℕ) (R : Grid) (j : ℕ) := RankHigh.K-(hiT l u R j*100001/RankHigh.K+1)
def topB (l u : ℕ) (R : Grid) (j : ℕ) := RankHigh.K-loT l u R (j+1)*99999/RankHigh.K
def off (l u : ℕ) (R : Grid) (j : ℕ) := (post l u R j).u/RankHigh.K+1
def tangent (t v c : ℕ) := 4320*(t*RankHigh.K^2-v^2*c)-1728*RankHigh.K*(RankHigh.K^2-t^2)

def carry (x S : ℕ) := if x=0 then 0 else x*S/RankHigh.K^3+1

def advance (l u : ℕ) (R : Grid) (j : ℕ) : Row :=
  let a := bot l u R j
  let c := topB l u R j
  let b := post l u R j
  let d := minD R j
  let S := 4*(c-b.g)^3
  let T := tangent (RankHigh.left j) (RankHigh.right j) c
  ⟨⟨b.l*RankHigh.f a (a-off l u R j)/RankHigh.K^3,b.u*RankHigh.f c c/RankHigh.K^3+1,
      b.g*RankHigh.f a (a-b.G)/RankHigh.K^3,b.G*RankHigh.f c (c-b.g)/RankHigh.K^3+1⟩,
    l*T/(1000*RankHigh.K^3),RankHigh.K,(R j).a*(RankHigh.K-l)*RankHigh.K^2/d+1,(R j).b*(RankHigh.K-l)*RankHigh.K^2/d+1,
    u*S/RankHigh.K^3+1,carry (R j).u S,carry (R j).v S⟩

def Good (l u : ℕ) (R : Grid) (j : ℕ) : Prop :=
  RankHigh.K^3 ≤ minD R j ∧ off l u R j ≤ bot l u R j ∧
  (post l u R j).G ≤ bot l u R j ∧ (post l u R j).g ≤ topB l u R j ∧
  0 < (R j).box.l ∧ 0 < (R j).box.g ∧
  (R j).w = 0
instance goodDec (l u : ℕ) (R : Grid) (j : ℕ) : Decidable (Good l u R j) := by
  unfold Good;infer_instance
def Last (l u : ℕ) (R : Grid) (j : ℕ) : Prop := 0 < (R j).box.l
instance lastDec (l u : ℕ) (R : Grid) (j : ℕ) : Decidable (Last l u R j) := by
  unfold Last;infer_instance

def endpoint (l u : ℕ) (R : Grid) := RankHigh.K-loT l u R 660*99999/RankHigh.K
def credit (l u : ℕ) (R : Grid) := 34000001*RankHigh.K^3+66000000^2*endpoint l u R^2
def second (l u : ℕ) := advance l u startRow
def third (l u : ℕ) := advance l u (second l u)
def fourth (l u : ℕ) := advance l u (third l u)

def Check (l u : ℕ) : Prop :=
  RankHigh.Bit (Good l u startRow) 340=true ∧
  RankHigh.Bit (Good l u (second l u)) 340=true ∧
  RankHigh.Bit (Good l u (third l u)) 340=true ∧
  RankHigh.Bit (Last l u (fourth l u)) 340=true ∧
  6*(RankHigh.K-l)*credit l u (fourth l u)+2*l*RankHigh.K^4 < 3*RankHigh.K^5
instance checkDec (l u : ℕ) : Decidable (Check l u) := by unfold Check;infer_instance
end RankCold

open Finset RankHigh
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500
namespace RankCold
noncomputable section
variable {n i j : ℕ} {h ρ : ℝ} {A Y : RankHigh.Profile} {R : Grid}

def dot (y z : Row) := RankHigh.r y.a*RankHigh.r z.u + RankHigh.r y.b*RankHigh.r z.v + RankHigh.r y.c*RankHigh.r z.w

def highBox (n : ℕ) (h : ℝ) (A : RankHigh.Profile) (R : Grid) : Prop :=
  ∀ j, 660 ≤ j → j < 1000 → ∀ i ∈ Ico (RankHigh.cut n j) (RankHigh.cut n (j+1)),
    ∃ s g : ℝ, RankCooling.shape i h A s g ∧
    RankHigh.r (R j).box.l ≤ s ∧ s ≤ RankHigh.r (R j).box.u ∧ RankHigh.r (R j).box.g ≤ g ∧ g ≤ RankHigh.r (R j).box.G ∧
    RankHigh.r (R j).fee ≤ RankCooling.extra n i h A (fun _ => 1) ∧
    ∀ k, j ≤ k → k < 1000 → ∀ x ∈ Ico (RankHigh.cut n k) (RankHigh.cut n (k+1)), i < x →
      RankHigh.delta A x i/h ≤ dot (R j) (R k)

lemma dot_pos (y z : Row) : 0 ≤ dot y z :=
  add_nonneg (add_nonneg (mul_nonneg (RankHigh.nn _) (RankHigh.nn _)) (mul_nonneg (RankHigh.nn _) (RankHigh.nn _))) (mul_nonneg (RankHigh.nn _) (RankHigh.nn _))

lemma base (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000) :
    highBox n h (RankHigh.start h) startRow := by
  intro j lo hi i p
  have inn := (RankHigh.index_bounds hh full hs lo hi p).1
  obtain ⟨s,g,row,ls,su,bg,gb⟩ := RankHigh.begin_rows hh full hs j lo hi i p
  have zero (x : ℕ) (ix : i<x) (xn : x<n) : RankHigh.delta (RankHigh.start h) x i=0 := by
    rw [row x xn,if_neg (by omega),if_neg (by omega)]
  refine ⟨s,g,⟨fun x hx => ?_,?_⟩,ls,su,bg,gb,?_,?_⟩
  · rw [row _ (hx.trans inn),if_pos hx]
  · rw [row _ inn,if_neg (by omega),if_pos rfl]
  · unfold RankCooling.extra RankCooling.weightedTail
    rw [sum_eq_zero (fun x hx => by
      obtain ⟨a,b⟩ := mem_Ico.mp hx
      simp only [zero x a b,zero_div,mul_zero])]
    simp [RankHigh.r,startRow]
  intro k jk kl x xp ix
  have xn := (RankHigh.index_bounds hh full hs (lo.trans jk) kl xp).1
  rw [zero _ ix xn,zero_div]
  exact dot_pos _ _

def cost (R : Grid) (y : Row) (j : ℕ) :=
  (RankHigh.r (part (fun k => (R k).u) j)*RankHigh.r y.a +
   RankHigh.r (part (fun k => (R k).v) j)*RankHigh.r y.b +
   RankHigh.r (part (fun k => (R k).w) j)*RankHigh.r y.c) * RankHigh.r 100001/100000000

lemma cost_piece (R : Grid) (y : Row) (j : ℕ) (hi : j<1000) :
    cost R y j = cost R y (j+1) + 2*RankHigh.r (RankHigh.right j)*dot y (R j)*RankHigh.r 100001 := by
  unfold cost part dot
  rw [RankHigh.add_tail _ hi,RankHigh.add_tail (fun k => 2*RankHigh.right k*(R k).v) hi,
      RankHigh.add_tail (fun k => 2*RankHigh.right k*(R k).w) hi]
  unfold RankHigh.r
  push_cast
  ring

lemma maxcost (R : Grid) (j : ℕ) : cost R (R j) j ≤ RankHigh.r (upperFee R j) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (((Nat.div_lt_iff_lt_mul (by decide : 0<RankHigh.K^3)).mp
      (Nat.lt_succ_self (totalFee R j*100001/RankHigh.K^3))).le)
  change (↑(totalFee R j*100001):ℝ) ≤ ↑(upperFee R j*RankHigh.K^3) at h
  unfold totalFee RankHigh.K at h
  unfold cost RankHigh.r
  push_cast at h
  linarith only [h]

lemma sum_cost (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (R : Grid) (y : Row) (j : ℕ) (hi : j ≤ 1000) (f : ℕ → ℝ)
    (rates : ∀ k, j ≤ k → k < 1000 → ∀ x ∈ Ico (RankHigh.cut n k) (RankHigh.cut n (k+1)),
      f x ≤ 2*RankHigh.r (RankHigh.right k)*dot y (R k)*h) :
    (∑ x ∈ Ico (RankHigh.cut n j) n, f x) ≤ cost R y j := by
  induction hi using Nat.decreasingInduction with
  | self => simp [RankHigh.cut_full,cost,part,tail,acc,RankHigh.r]
  | of_succ j hj ih =>
    have jm := RankHigh.cut_mono n hj
    rw [RankHigh.cut_full] at jm
    rw [← sum_Ico_consecutive _ (RankHigh.cut_mono n (Nat.le_succ j)) jm,cost_piece _ _ _ hj]
    have a := sum_le_sum (rates j le_rfl hj)
    rw [sum_const,nsmul_eq_mul] at a
    have b := ih fun k l u => rates k (by omega) u
    have c := mul_le_mul_of_nonneg_left (RankHigh.piece n j h hh full hs).2
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (RankHigh.nn (RankHigh.right j))) (dot_pos y (R j)))
    linarith only [a,b,c]

lemma high_cost (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (lo : 660 ≤ j) (hi : j < 1000) (p : i ∈ Ico (RankHigh.cut n j) (RankHigh.cut n (j+1)))
    (ex : ∀ k, j ≤ k → k < 1000 → ∀ x ∈ Ico (RankHigh.cut n k) (RankHigh.cut n (k+1)), i < x →
      RankHigh.delta A x i/h ≤ dot (R j) (R k)) :
    RankCooling.extra n i h A (fun _ => 1) ≤ RankHigh.r (upperFee R j) := by
  let f (x : ℕ) := if i<x then RankHigh.prob h x*(RankHigh.delta A x i/h) else 0
  have e : (∑ x ∈ Ico (RankHigh.cut n j) n, f x) = RankCooling.extra n i h A (fun _ => 1) := by
    have inn := (RankHigh.index_bounds hh full hs lo hi p).1
    rw [← sum_Ico_consecutive _ ((mem_Ico.mp p).1.trans (Nat.le_succ i)) inn,
      sum_eq_zero (s:=Ico (RankHigh.cut n j) (i+1)) (fun x hx => by
        unfold f;rw [if_neg (Nat.not_lt.mpr (Nat.le_of_lt_succ (mem_Ico.mp hx).2))]),zero_add]
    exact sum_congr rfl fun x hx => by unfold f;simp only [if_pos (show i<x from (mem_Ico.mp hx).1),one_mul]
  refine le_trans (le_of_eq e.symm) ((sum_cost hh full hs R (R j) j hi.le f ?_).trans (maxcost R j))
  intro k jk kl x xp
  have v := (RankHigh.index_bounds hh full hs (lo.trans jk) kl xp).2.2
  have b : RankHigh.prob h x ≤ 2*RankHigh.r (RankHigh.right k)*h := by
    rw [RankHigh.prob,RankHigh.point_step]
    linarith only [mul_le_mul_of_nonneg_right v hh.le,sq_nonneg h]
  unfold f
  split_ifs with ix
  · rw [mul_right_comm _ _ h]
    exact mul_le_mul_of_nonneg_left (ex _ jk kl x xp ix) (RankHigh.prob_pos hh x).le |>.trans
      (mul_le_mul_of_nonneg_right b (dot_pos _ _))
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (RankHigh.nn _)) (dot_pos _ _)) hh.le
end
end RankCold

open Finset
set_option maxHeartbeats 2900000
open RankHigh
namespace RankCold
noncomputable section

lemma lower_ratio {v s G p t h C Z e E : ℝ}
    (v0 : 0 ≤ v) (s0 : 0 < s) (p0 : 0 ≤ p)
    (t0 : 0 ≤ t) (hh : 0 < h) (tv : t+h ≤ v)
    (sC : s ≤ C) (z0 : 0 ≤ Z) (zG : Z ≤ G)
    (e0 : 0 ≤ e) (eE : e ≤ E)
    (est : p*(RankHigh.wt v s G+E) ≤ s) :
    p*(RankHigh.den t h C Z+e) ≤ C := by
  have E0 := e0.trans eE
  have c0 := s0.le.trans sC
  have vt : t ≤ v := by linarith only [tv,hh]
  have m := RankHigh.mono_wt t0 c0 z0 vt le_rfl zG
  have de : RankHigh.den t h C Z ≤ RankHigh.wt v C G := by
    unfold RankHigh.den RankHigh.wt
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 vt 2) c0,
      mul_le_mul (show 2*t+h ≤ 2*v by linarith only [tv,hh]) zG z0 (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add de eE) p0) ?_
  apply le_of_mul_le_mul_left _ s0
  unfold RankHigh.wt at *
  linarith only [mul_le_mul_of_nonneg_left est c0,
    mul_le_mul_of_nonneg_left sC (by have := z0.trans zG; positivity : 0 ≤ p*(2*v*G+E))]

lemma lower_atom {v S g b t h C Z e E : ℝ}
    (v0 : 0 ≤ v) (g0 : 0 < g) (b0 : 0 ≤ b)
    (t0 : 0 ≤ t) (hh : 0 < h) (tv : t+h ≤ v)
    (c0 : 0 ≤ C) (cS : C ≤ S) (gz : g ≤ Z)
    (e0 : 0 ≤ e) (eE : e ≤ E)
    (est : b*(RankHigh.wt v S g+E) ≤ g) :
    b*(RankHigh.den t h C Z+e) ≤ Z := by
  have E0 := e0.trans eE
  have z0 := g0.le.trans gz
  have vt : t ≤ v := by linarith only [tv,hh]
  have de : RankHigh.den t h C Z ≤ RankHigh.wt v S Z := by
    unfold RankHigh.den RankHigh.wt
    linarith only [mul_le_mul (pow_le_pow_left₀ t0 vt 2) cS c0 (sq_nonneg v),
      mul_le_mul_of_nonneg_right (show 2*t+h ≤ 2*v by linarith only [tv,hh]) z0]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add de eE) b0) ?_
  apply le_of_mul_le_mul_left _ g0
  have s0 := c0.trans cS
  unfold RankHigh.wt at *
  linarith only [mul_le_mul_of_nonneg_left est z0,
    mul_le_mul_of_nonneg_left gz (by positivity : 0 ≤ b*(v^2*S+E))]

lemma upper_ratio {T S g q t h C Z e E : ℝ}
    (T0 : 0 ≤ T) (S0 : 0 < S) (g0 : 0 ≤ g) (q0 : 0 ≤ q)
    (Tt : T ≤ t) (hh : 0 < h) (c0 : 0 ≤ C) (cS : C ≤ S) (gz : g ≤ Z)
    (e0 : 0 ≤ e) (eE : e ≤ E)
    (est : S ≤ q*(RankHigh.wt T S g+e)) :
    C ≤ q*(RankHigh.den t h C Z+E) := by
  have E0 := e0.trans eE
  have z0 := g0.trans gz
  have de : RankHigh.wt T C g ≤ RankHigh.den t h C Z := by
    unfold RankHigh.den RankHigh.wt
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ T0 Tt 2) c0,
      mul_le_mul (show 2*T ≤ 2*t+h by linarith only [Tt,hh]) gz g0
        (by have := T0.trans Tt; positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add de eE) q0)
  apply le_of_mul_le_mul_left _ S0
  unfold RankHigh.wt at *
  linarith only [mul_le_mul_of_nonneg_left est c0,
    mul_le_mul_of_nonneg_left cS (by positivity : 0 ≤ q*(2*T*g+e))]

lemma upper_atom {T s G B t h C Z e E : ℝ}
    (T0 : 0 ≤ T) (G0 : 0 < G) (s0 : 0 ≤ s) (B0 : 0 ≤ B)
    (Tt : T ≤ t) (hh : 0 < h) (z0 : 0 ≤ Z) (zG : Z ≤ G) (sc : s ≤ C)
    (e0 : 0 ≤ e) (eE : e ≤ E)
    (est : G ≤ B*(RankHigh.wt T s G+e)) :
    Z ≤ B*(RankHigh.den t h C Z+E) := by
  have E0 := e0.trans eE
  have de : RankHigh.wt T s Z ≤ RankHigh.den t h C Z := by
    unfold RankHigh.den RankHigh.wt
    linarith only [mul_le_mul (pow_le_pow_left₀ T0 Tt 2) sc s0 (sq_nonneg t),
      mul_le_mul_of_nonneg_right (show 2*T ≤ 2*t+h by linarith only [Tt,hh]) z0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add de eE) B0)
  apply le_of_mul_le_mul_left _ G0
  unfold RankHigh.wt at *
  linarith only [mul_le_mul_of_nonneg_left est z0,
    mul_le_mul_of_nonneg_left zG (by positivity : 0 ≤ B*(T^2*s+e))]

end
end RankCold

open RankHigh Finset
set_option maxHeartbeats 3900000
set_option maxRecDepth 5500
namespace RankCold
noncomputable section

lemma floor_rate (t x b e z : ℕ) :
    let p := z*RankHigh.K^3/max (RankHigh.K^3) (widthE t x b e)
    RankHigh.r p ≤ RankHigh.r z ∧ RankHigh.r p*(RankHigh.wt (RankHigh.r t) (RankHigh.r x) (RankHigh.r b)+RankHigh.r e) ≤ RankHigh.r z := by
  intro p
  have d : p * max (RankHigh.K^3) (widthE t x b e) ≤ z*RankHigh.K^3 := Nat.div_mul_le_self _ _
  have q := (Nat.mul_le_mul_left p (le_max_left _ _)).trans d
  have w := (Nat.mul_le_mul_left p (le_max_right _ _)).trans d
  have a := Nat.cast_le (α:=ℝ) |>.mpr q
  have c := Nat.cast_le (α:=ℝ) |>.mpr w
  unfold widthE RankHigh.width at c
  unfold RankHigh.K at a c
  push_cast at a c
  unfold RankHigh.r RankHigh.wt
  constructor <;> linarith only [a,c]

lemma ceil_rate (t x b e z : ℕ) (pos : 1 ≤ RankHigh.wt (RankHigh.r t) (RankHigh.r x) (RankHigh.r b)+RankHigh.r e) :
    let p := z*RankHigh.K^3/max (RankHigh.K^3) (widthE t x b e)+1
    RankHigh.r z ≤ RankHigh.r p*(RankHigh.wt (RankHigh.r t) (RankHigh.r x) (RankHigh.r b)+RankHigh.r e) := by
  intro p
  have a : RankHigh.K^3 ≤ widthE t x b e := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    unfold widthE RankHigh.width RankHigh.K
    unfold RankHigh.wt RankHigh.r at pos
    push_cast
    linarith only [pos]
  have b0 : 0 < max (RankHigh.K^3) (widthE t x b e) := lt_of_lt_of_le (by decide : 0 < RankHigh.K^3) (le_max_left _ _)
  have d : z*RankHigh.K^3 ≤ p * max (RankHigh.K^3) (widthE t x b e) :=
    ((Nat.div_lt_iff_lt_mul b0).mp (Nat.lt_succ_self _)).le
  rw [max_eq_right a] at d
  have c := Nat.cast_le (α:=ℝ) |>.mpr d
  unfold widthE RankHigh.width RankHigh.K at c
  push_cast at c
  unfold RankHigh.r RankHigh.wt
  linarith only [c]

lemma read_full {R : Grid} {j : ℕ} (b : RankHigh.K^3 ≤ minD R j) :
    1 ≤ RankHigh.wt (RankHigh.r (RankHigh.left j)) (RankHigh.r (R j).box.l) (RankHigh.r (R j).box.g)+RankHigh.r (R j).fee := by
  have z := Nat.cast_le (α:=ℝ) |>.mpr b
  unfold minD widthE RankHigh.width RankHigh.K at z
  push_cast at z
  unfold RankHigh.wt RankHigh.r
  linarith only [z]

lemma nat_low (a b : ℕ) : (↑(a/b):ℝ)*b ≤ a := by exact_mod_cast Nat.div_mul_le_self a b
lemma nat_high (a b : ℕ) (b0 : 0<b) : (a:ℝ) ≤ (↑(a/b)+1:ℝ)*b := by
  exact_mod_cast ((Nat.div_lt_iff_lt_mul b0).mp (Nat.lt_succ_self (a/b))).le

lemma blend_eq (x l : ℕ) (le : l ≤ RankHigh.K) :
    (↑(blend x l):ℝ)/100000000^2 = RankHigh.r l+(1-RankHigh.r l)*RankHigh.r x := by
  unfold blend RankHigh.r
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub le]
  unfold RankHigh.K
  push_cast
  ring

lemma low_blend (x l u : ℕ) (lu : l ≤ u) (uk : u ≤ RankHigh.K) {ρ : ℝ}
    (pl : RankHigh.r l ≤ ρ) (pu : ρ ≤ RankHigh.r u) :
    RankHigh.r (min (blend x l) (blend x u)/RankHigh.K) ≤ ρ+(1-ρ)*RankHigh.r x := by
  let y := min (blend x l) (blend x u)
  have m : RankHigh.r (y/RankHigh.K) ≤ (↑y:ℝ)/100000000^2 := by
    have a := nat_low y RankHigh.K
    rw [show (RankHigh.K:ℝ) = 100000000 by norm_num [RankHigh.K]] at a
    unfold RankHigh.r
    linarith only [a]
  refine m.trans ?_
  rcases le_total (RankHigh.r x) 1 with e|e
  · refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (min_le_left _ _))
      (by norm_num)) ?_
    rw [blend_eq x l (lu.trans uk)]
    linarith only [mul_nonneg (sub_nonneg.mpr pl) (sub_nonneg.mpr e)]
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (min_le_right _ _))
    (by norm_num)) ?_
  rw [blend_eq x u uk]
  linarith only [mul_nonneg (sub_nonneg.mpr pu) (sub_nonneg.mpr e)]

lemma upper_blend (x l u : ℕ) (lu : l ≤ u) (uk : u ≤ RankHigh.K) {ρ : ℝ}
    (pl : RankHigh.r l ≤ ρ) (pu : ρ ≤ RankHigh.r u) :
    ρ+(1-ρ)*RankHigh.r x ≤ RankHigh.r (max (blend x l) (blend x u)/RankHigh.K+1) := by
  let y := max (blend x l) (blend x u)
  have m : (↑y:ℝ)/100000000^2 ≤ RankHigh.r (y/RankHigh.K+1) := by
    have a := nat_high y RankHigh.K (by decide)
    rw [show (RankHigh.K:ℝ) = 100000000 by norm_num [RankHigh.K]] at a
    unfold RankHigh.r
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [a]
  refine le_trans ?_ m
  rcases le_total (RankHigh.r x) 1 with e|e
  · refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (le_max_right _ _))
      (by norm_num))
    rw [blend_eq x u uk]
    linarith only [mul_nonneg (sub_nonneg.mpr pu) (sub_nonneg.mpr e)]
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (le_max_left _ _))
    (by norm_num))
  rw [blend_eq x l (lu.trans uk)]
  linarith only [mul_nonneg (sub_nonneg.mpr pl) (sub_nonneg.mpr e)]

lemma low_g (x u : ℕ) (uk : u ≤ RankHigh.K) {ρ : ℝ} (pu : ρ ≤ RankHigh.r u) :
    RankHigh.r ((RankHigh.K-u)*x/RankHigh.K) ≤ (1-ρ)*RankHigh.r x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sub_le_sub_left pu 1) (RankHigh.nn _))
  have b := nat_low ((RankHigh.K-u)*x) RankHigh.K
  rw [Nat.cast_mul,Nat.cast_sub uk] at b
  unfold RankHigh.r RankHigh.K at *
  push_cast at b
  linarith only [b]

lemma high_g (x l : ℕ) (lk : l ≤ RankHigh.K) {ρ : ℝ} (pl : RankHigh.r l ≤ ρ) :
    1/100000000+(1-ρ)*RankHigh.r x ≤ RankHigh.r ((RankHigh.K-l)*x/RankHigh.K+2) := by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_left pl 1) (RankHigh.nn _))) ?_
  have b := nat_high ((RankHigh.K-l)*x) RankHigh.K (by decide)
  rw [Nat.cast_mul,Nat.cast_sub lk] at b
  unfold RankHigh.r RankHigh.K at *
  push_cast at b ⊢
  linarith only [b]
end
end RankCold

open RankHigh Finset
set_option maxHeartbeats 4700000
set_option maxRecDepth 5500
namespace RankCold
noncomputable section
variable {n i j l u : ℕ} {h ρ : ℝ} {A Y : RankHigh.Profile} {R : Grid}

structure Rate (l u : ℕ) (ρ : ℝ) : Prop where
  lu : l ≤ u
  uk : u ≤ RankHigh.K
  low : RankHigh.r l ≤ ρ
  high : ρ ≤ RankHigh.r u

lemma Rate.nn (a : Rate l u ρ) : 0 ≤ ρ := (RankHigh.nn _).trans a.low
lemma Rate.up (a : Rate l u ρ) : ρ ≤ 1 := by
  have b := Nat.cast_le (α:=ℝ) |>.mpr a.uk
  refine a.high.trans ?_
  unfold RankHigh.r
  unfold RankHigh.K at b
  push_cast at b
  linarith only [b]

def Changed (n : ℕ) (h : ℝ) (Y : RankHigh.Profile) (T : RankHigh.Table) : Prop :=
  ∀ j, 660 ≤ j → j<1000 → ∀ i ∈ Ico (RankHigh.cut n j) (RankHigh.cut n (j+1)),
  ∃ s g : ℝ, RankCooling.shape i h Y s g ∧ RankHigh.r (T j).l ≤ s ∧ s ≤ RankHigh.r (T j).u ∧
    RankHigh.r (T j).g ≤ g ∧ g ≤ RankHigh.r (T j).G

lemma density_low (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (before : highBox n h A R)
    (lo : 660 ≤ j) (hi : j<1000) (p : i ∈ Ico (RankHigh.cut n j) (RankHigh.cut n (j+1))) :
    RankHigh.wt (RankHigh.r (RankHigh.left j)) (RankHigh.r (R j).box.l) (RankHigh.r (R j).box.g)+RankHigh.r (R j).fee ≤
      RankCooling.density n h A i := by
  obtain ⟨inn,ti,_⟩ := RankHigh.index_bounds hh full hs lo hi p
  obtain ⟨s,g,sh,ls,_,bg,_,ec,_⟩ := before _ lo hi i p
  rw [RankCooling.actual_density hh inn sh]
  refine add_le_add ((RankHigh.mono_wt (RankHigh.nn _) (RankHigh.nn _) (RankHigh.nn _) ti ls bg).trans ?_) ec
  unfold RankHigh.den RankHigh.wt
  linarith only [mul_nonneg hh.le ((RankHigh.nn _).trans bg)]

lemma density_high (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (before : highBox n h A R) (table : RankHigh.Bit (Good l u R) 340=true)
    (lo : 660 ≤ j) (hi : j<1000) (p : i ∈ Ico (RankHigh.cut n j) (RankHigh.cut n (j+1))) :
    1 ≤ RankCooling.density n h A i :=
  (read_full (R:=R) (j:=j) (RankHigh.rows table j lo hi).1).trans (density_low hh full hs before lo hi p)

lemma scale_row (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l u ρ) (before : highBox n h A R)
    (sat : RankHigh.Saturates n h A Y) (table : RankHigh.Bit (Good l u R) 340=true) :
    Changed n h (RankCooling.mix h ρ Y) (post l u R) := by
  intro j lo hi i p
  obtain ⟨inn,ti,v⟩ := RankHigh.index_bounds hh full hs lo hi p
  obtain ⟨s,g,row,ls,su,bg,gb,ec,ex⟩ := before _ lo hi i p
  have ce := high_cost hh full hs lo hi p ex
  have cert := RankHigh.rows table j lo hi
  obtain ⟨ub,_,_,_,ll,gg,_⟩ := cert
  have lp : 0 < RankHigh.r (R j).box.l := by unfold RankHigh.r; positivity
  have gp : 0 < RankHigh.r (R j).box.g := by unfold RankHigh.r; positivity
  have s0 := lp.trans_le ls
  have g0 := gp.trans_le bg
  have t0 := RankHigh.nn (RankHigh.left j)
  have t1 := RankHigh.point_nn hh i
  have e0 := RankHigh.nn (R j).fee
  have bound := read_full (R:=R) (j:=j) ub
  have eq := RankCooling.actual_density hh inn row
  let d := RankCooling.density n h A i
  have big : 1 ≤ d := density_high hh full hs before table lo hi p
  have dp := zero_lt_one.trans_le big
  have lsu := ls.trans su
  have lgb := bg.trans gb
  have up1 := bound.trans (add_le_add (RankHigh.mono_wt t0 lp.le gp.le le_rfl lsu le_rfl) le_rfl)
  have up2 := bound.trans (add_le_add (RankHigh.mono_wt t0 lp.le gp.le le_rfl le_rfl lgb) le_rfl)
  have a : RankHigh.r (raw R j).l ≤ s/d := by
    refine (le_div_iff₀ dp).mpr ?_
    unfold d
    rw [eq]
    exact lower_ratio (RankHigh.nn _) lp (RankHigh.nn _) t1 hh v ls g0.le gb (e0.trans ec) ce
      (floor_rate _ _ _ _ _).2
  have b : s/d ≤ RankHigh.r (raw R j).u := by
    refine (div_le_iff₀ dp).mpr ?_
    unfold d
    rw [eq]
    exact upper_ratio t0 (s0.trans_le su) gp.le (RankHigh.nn _) ti hh s0.le su bg e0 ec
      (ceil_rate _ _ _ _ _ up1)
  have c : RankHigh.r (raw R j).g ≤ g/d := by
    refine (le_div_iff₀ dp).mpr ?_
    unfold d
    rw [eq]
    exact lower_atom (RankHigh.nn _) gp (RankHigh.nn _) t1 hh v s0.le su bg (e0.trans ec) ce
      (floor_rate _ _ _ _ _).2
  have w : g/d ≤ RankHigh.r (raw R j).G := by
    refine (div_le_iff₀ dp).mpr ?_
    unfold d
    rw [eq]
    exact upper_atom t0 (g0.trans_le gb) lp.le (RankHigh.nn _) ti hh g0.le gb ls e0 ec
      (ceil_rate _ _ _ _ _ up2)
  have z := sub_nonneg.mpr rate.up
  refine ⟨_,_,RankCooling.new_shape hh inn sat big s g row,?_,?_,?_,?_⟩
  · rw [mul_div_assoc]
    exact (low_blend (raw R j).l _ _ rate.lu rate.uk rate.low rate.high).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left a z))
  · rw [mul_div_assoc]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left b z)).trans
      (upper_blend (raw R j).u _ _ rate.lu rate.uk rate.low rate.high)
  · rw [mul_div_assoc]
    exact (low_g (raw R j).g _ rate.uk rate.high).trans
      ((mul_le_mul_of_nonneg_left c z).trans (le_add_of_nonneg_left (mul_nonneg rate.nn hh.le)))
  rw [mul_div_assoc]
  exact (add_le_add (le_trans (mul_le_of_le_one_left hh.le rate.up) hs)
    (mul_le_mul_of_nonneg_left w z)).trans
      (high_g (raw R j).G _ (rate.lu.trans rate.uk) rate.low)
end
end RankCold

set_option maxHeartbeats 42000000
set_option maxRecDepth 9500
namespace RankCold
lemma part0 : Check 0 390000 := by decide +kernel
lemma part1 : Check 390000 780000 := by decide +kernel
lemma part2 : Check 780000 1170000 := by decide +kernel
lemma part3 : Check 1170000 1560000 := by decide +kernel
lemma part4 : Check 1560000 1950000 := by decide +kernel
lemma part5 : Check 1950000 2330000 := by decide +kernel
lemma part6 : Check 2330000 2710000 := by decide +kernel
lemma part7 : Check 2710000 3090000 := by decide +kernel
lemma part8 : Check 3090000 3460000 := by decide +kernel
lemma part9 : Check 3460000 3820000 := by decide +kernel
lemma part10 : Check 3820000 4180000 := by decide +kernel
lemma part11 : Check 4180000 4530000 := by decide +kernel
lemma part12 : Check 4530000 4870000 := by decide +kernel
end RankCold

theorem condorcet_rank_redraw_grid (ρ : ℝ) (hp : 0 ≤ ρ) (hr : ρ ≤ 487/10000) :
    ∃ l u : ℕ, RankCold.Rate l u ρ ∧ RankCold.Check l u := by
  rcases le_total ρ (390000/100000000) with h0|h0
  · exact ⟨0, 390000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part0⟩
  rcases le_total ρ (780000/100000000) with h1|h1
  · exact ⟨390000, 780000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part1⟩
  rcases le_total ρ (1170000/100000000) with h2|h2
  · exact ⟨780000, 1170000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part2⟩
  rcases le_total ρ (1560000/100000000) with h3|h3
  · exact ⟨1170000, 1560000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part3⟩
  rcases le_total ρ (1950000/100000000) with h4|h4
  · exact ⟨1560000, 1950000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part4⟩
  rcases le_total ρ (2330000/100000000) with h5|h5
  · exact ⟨1950000, 2330000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part5⟩
  rcases le_total ρ (2710000/100000000) with h6|h6
  · exact ⟨2330000, 2710000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part6⟩
  rcases le_total ρ (3090000/100000000) with h7|h7
  · exact ⟨2710000, 3090000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part7⟩
  rcases le_total ρ (3460000/100000000) with h8|h8
  · exact ⟨3090000, 3460000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part8⟩
  rcases le_total ρ (3820000/100000000) with h9|h9
  · exact ⟨3460000, 3820000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part9⟩
  rcases le_total ρ (4180000/100000000) with h10|h10
  · exact ⟨3820000, 4180000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part10⟩
  rcases le_total ρ (4530000/100000000) with h11|h11
  · exact ⟨4180000, 4530000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part11⟩
  exact ⟨4530000, 4870000, ⟨by decide, by decide, by unfold RankHigh.r;push_cast;linarith, by unfold RankHigh.r;push_cast;linarith⟩, RankCold.part12⟩
