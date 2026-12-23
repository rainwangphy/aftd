import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankRedrawExcess
import AFTD.Kb.GameTheoryEconomics.CondorcetRankRedrawGrid
import AFTD.Kb.GameTheoryEconomics.CondorcetRankFixedRedrawObstruction
import AFTD.Kb.GameTheoryEconomics.CondorcetRankHighSaturationObstruction
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# condorcet_rank_single_boost_high

Topic: social_choice   Node: 98cc0cd12ce3

Provenance: helper lemma. OP-4157, IN-2610. A necessary condition on the final committee in a variable redraw strategy for condorcet_four_opposition_of_rank_calibration. See the shared-pair calculations in state/campaigns/condorcet_four_tools/redraw_gain.md. This is only the upper range of cutoffs. The full clipped price and general sharing conditions remain open.

On at least 100 million equal rank bins, take the maximum of two shared and two private uniforms. Apply four transitions satisfying RankHigh.Saturates. After each transition replace its output by an independent uniform with probabilities .08, .115, .08 and .08 in that order. Each new input is the maximum of four copies of the preceding mixed output independent given the shared maximum. At every cutoff from floor(.66n) through n, the probability that the two shared ranks and two conditionally independent final mixed outputs are strictly below it plus the uniform mass at or above it is at least .501.
-/

open Finset RankHigh RankCooling RankCold
namespace RankBoost
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
def major (R : Grid) (j : ℕ) :=
  widthE (right j) (R j).box.u (R j).box.G (upperFee R j)
def minorPart (F : ℕ → ℕ) (j : ℕ) := RankHigh.tail (fun k => 2*left k*F k) j
def charge (L : Grid) (j : ℕ) :=
  (minorPart (fun k => (L k).u) (j+1)*(L j).a+
   minorPart (fun k => (L k).v) (j+1)*(L j).b+
   minorPart (fun k => (L k).w) (j+1)*(L j).c)*99999/K^3
def pre (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => pre f j + if 660≤ j then f j else 0
def scaleUp (l : ℕ) (R : Grid) (i : ℕ) : Row :=
  ⟨(R i).box,0,l,(advance l l R i).b,(advance l l R i).c,0,0,0⟩
def prep (y : Row) : Row := ⟨y.box,0,0,0,0,K,y.u,y.v⟩
def dropN (l : ℕ) (R : Grid) (k : ℕ) :=
  let T := scaleUp l R
  (pre (fun j => (T j).a) (k+1)*K+pre (fun j => (T j).b) (k+1)*(R k).u+
    pre (fun j => (T j).c) (k+1)*(R k).v)*100001/K^2+1
def floorN (l : ℕ) (R : Grid) (k : ℕ) := bot l l R k - (post l l R k).G - dropN l R k
def below (l : ℕ) (R L : Grid) (k : ℕ) : Row :=
  let s := 4*(floorN l R k)^3
  ⟨(L k).box,0,K,(L k).a*(K-l)*K^2/major R k,(L k).b*(K-l)*K^2/major R k,
    l*s/K^3,(L k).u*s/K^3,(L k).v*s/K^3⟩
def repriced (T : Grid) (g : ℕ → ℕ) (j : ℕ) : Row := {T j with fee := g j}
def above (l : ℕ) (R L : Grid) (j : ℕ) : Row :=
  repriced (advance l l R) (charge (below l R L)) j
def test (l : ℕ) (R L : Grid) (j : ℕ) : Prop :=
  Good l l R j ∧ (L j).w=0 ∧ 0< major R j
instance (l : ℕ) (R L : Grid) (j : ℕ) : Decidable (test l R L j) := by unfold test; infer_instance
def r2 := above 8000000 startRow startRow
def l2 := below 8000000 startRow startRow
def r3 := above 11500000 r2 l2
def l3 := below 11500000 r2 l2
def r4 := above 8000000 r3 l3
def lastDen (R : Grid) (j : ℕ) := widthE (left j) (R j).box.u (R j).box.g (R j).fee
def rawU (R : Grid) (j : ℕ) := (R j).box.u*K^3/lastDen R j+1
def highU (R : Grid) (j : ℕ) := blend (rawU R j) 8000000/K+1
def lowZ (R : Grid) (j : ℕ) := K-(RankHigh.tail (highU R) j*100001/K+1)
def waste (R : Grid) (j : ℕ) := (K^3-minD R j)/K^2+1
def EndTest (R : Grid) (j : ℕ) : Prop :=
  0<(R j).box.l ∧ 0< lastDen R j ∧
  5014*K^4+10000*right j*K^3 ≤ 10000*((left j)^2*(lowZ R j)^2+K^4)
instance (R : Grid) (j : ℕ) : Decidable (EndTest R j) := by unfold EndTest;infer_instance

noncomputable section
set_option maxHeartbeats 4300000
variable {n i j k l : ℕ} {h ρ : ℝ} {A Y : RankHigh.Profile} {R L : Grid}
def money (R : Grid) (y : Row) (j : ℕ) :=
  (r (minorPart (fun k => (R k).u) j)*r y.a + r (minorPart (fun k => (R k).v) j)*r y.b +
   r (minorPart (fun k => (R k).w) j)*r y.c) * r 99999/100000000
lemma minor_eq (R : Grid) (y : Row) (j : ℕ) (hi : j<1000) :
    money R y j = money R y (j+1) + 2*r (left j)*dot y (R j)*r 99999 := by
  unfold money minorPart dot
  rw [add_tail _ hi,add_tail (fun k => 2*left k*(R k).v) hi,
      add_tail (fun k => 2*left k*(R k).w) hi]
  unfold r
  push_cast
  ring
lemma mn (R : Grid) (j : ℕ) : r (charge R j) ≤ money R (R j) (j+1) := by
  unfold charge
  have a := nat_low ((minorPart (fun k => (R k).u) (j+1)*(R j).a+
    minorPart (fun k => (R k).v) (j+1)*(R j).b+
    minorPart (fun k => (R k).w) (j+1)*(R j).c)*99999) (K^3)
  unfold money r K at *
  push_cast at *
  linarith only [a]

lemma sum_min (hh : 0< h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (R : Grid) (y : Row) (j : ℕ) (hi : j ≤ 1000) (f : ℕ → ℝ)
    (rates : ∀ k, j ≤ k → k < 1000 → ∀ x ∈ Ico (cut n k) (cut n (k+1)),
      2*r (left k)*dot y (R k)*h ≤ f x) :
    money R y j ≤ ∑ x ∈ Ico (cut n j) n, f x := by
  induction hi using Nat.decreasingInduction with
  | self => simp [cut_full,money,minorPart,RankHigh.tail,acc,r]
  | of_succ j hj ih =>
    have jm := cut_mono n hj
    rw [cut_full] at jm
    rw [← sum_Ico_consecutive _ (cut_mono n (Nat.le_succ j)) jm,minor_eq _ _ _ hj]
    have a := sum_le_sum (rates j le_rfl hj)
    rw [sum_const,nsmul_eq_mul] at a
    have b := ih fun k l u => rates k (by omega) u
    have c := mul_le_mul_of_nonneg_left (piece n j h hh full hs).1
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (nn (left j))) (dot_pos y (R j)))
    linarith only [a,b,c]

def Minor (n : ℕ) (h : ℝ) (A : RankHigh.Profile) (L : Grid) :=
  ∀ j, 660≤ j → j<1000 → ∀ i ∈ Ico (cut n j) (cut n (j+1)),
    ∀ k,j< k → k<1000 → ∀ x ∈ Ico (cut n k) (cut n (k+1)),
      dot (L j) (L k) ≤ RankHigh.delta A x i/h

lemma charge_ok (hh : 0< h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (mono : ∀ x< n, ∀ i< n, 0≤ RankHigh.delta A x i) (bound : Minor n h A L)
    (lo : 660 ≤ j) (hi : j < 1000) (p : i ∈ Ico (cut n j) (cut n (j+1))) :
    r (charge L j) ≤ extra n i h A (fun _ => 1) := by
  have inn := (index_bounds hh full hs lo hi p).1
  have ic : i+1 ≤ cut n (j+1) := (mem_Ico.mp p).2
  have cn := cut_mono n hi
  rw [cut_full] at cn
  unfold extra weightedTail
  simp only [one_mul]
  rw [← sum_Ico_consecutive _ ic cn]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg (fun x hx => mul_nonneg (prob_pos hh x).le
      (div_nonneg (mono x ((mem_Ico.mp hx).2.trans_le cn) i inn) hh.le))
  refine (mn L j).trans (sum_min hh full hs L _ _ hi _ ?_)
  intro k jk kl x xp
  have v := (index_bounds hh full hs (lo.trans (by omega)) kl xp).2.1
  have b : 2*r (left k)*h ≤ prob h x := by
    rw [prob,point_step]
    linarith only [mul_le_mul_of_nonneg_right v hh.le,sq_nonneg h]
  rw [mul_right_comm _ _ h]
  exact mul_le_mul b (bound _ lo hi _ p k jk kl x xp) (dot_pos _ _) (prob_pos hh _).le

lemma initLow (hh : 0< h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000) :
    Minor n h (RankHigh.start h) startRow := by
  intro j lo hi i p k jk kl x xp
  have a : i< x := (mem_Ico.mp p).2.trans_le ((cut_mono n jk).trans (mem_Ico.mp xp).1)
  simp [dot,startRow,r,RankHigh.delta,RankHigh.start,show ¬x< i+1 by omega,show ¬x< i by omega]

lemma largeD (hh : 0< h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (before : highBox n h A R)
    (lo : 660≤ j) (hi : j<1000) (p : i ∈ Ico (cut n j) (cut n (j+1))) :
    density n h A i ≤ RankHigh.wt (r (right j)) (r (R j).box.u) (r (R j).box.G)+r (upperFee R j) := by
  obtain ⟨inn,ti,v⟩ := index_bounds hh full hs lo hi p
  obtain ⟨s,g,row,ls,su,bg,gb,ec,ex⟩ := before _ lo hi i p
  rw [actual_density hh inn row]
  apply add_le_add _ (high_cost hh full hs lo hi p ex)
  have u := (nn _).trans ls
  have m := (nn _).trans bg
  have a := point_nn hh i
  unfold den RankHigh.wt
  exact add_le_add (mul_le_mul (pow_le_pow_left₀ a (by linarith : point h i≤ r (right j)) 2)
    su u (by positivity)) (mul_le_mul (by linarith) gb m (by have := nn (right j); positivity))

def preCost (T : Grid) (y : Row) (k : ℕ) :=
  (r (pre (fun j => (T j).a) k)*r y.u+r (pre (fun j => (T j).b) k)*r y.v+
    r (pre (fun j => (T j).c) k)*r y.w)*r 100001
lemma pre_succ (T : Grid) (y : Row) (j : ℕ) (lo : 660≤ j) :
    preCost T y (j+1)=preCost T y j + dot (T j) y*r 100001 := by
  simp only [preCost,pre,if_pos lo,dot,r,Nat.cast_add]
  ring
lemma preMax (l : ℕ) (R : Grid) (k : ℕ) :
    preCost (scaleUp l R) (prep (R k)) (k+1) ≤ r (dropN l R k) := by
  let T := scaleUp l R
  have a := nat_high ((pre (fun j => (T j).a) (k+1)*K+pre (fun j => (T j).b) (k+1)*(R k).u+
    pre (fun j => (T j).c) (k+1)*(R k).v)*100001) (K^2) (by decide)
  unfold preCost prep dropN r
  dsimp only
  unfold T K at a
  unfold K
  push_cast at *
  linarith only [a]

lemma prefix_sum (hh : 0< h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (T : Grid) (y : Row) (k : ℕ) (hi : 660≤ k) (f : ℕ → ℝ)
    (rates : ∀ j, 660≤ j → j< k → ∀ i ∈ Ico (cut n j) (cut n (j+1)),
       f i ≤ dot (T j) y*h) :
    ∑ i ∈ Ico (cut n 660) (cut n k),f i ≤ preCost T y k := by
  induction k, hi using Nat.le_induction with
  | base =>
    rw [Ico_self,sum_empty]
    unfold preCost r
    positivity
  | succ k hi ih =>
    rw [← sum_Ico_consecutive _ (cut_mono n hi) (cut_mono n (Nat.le_succ k)),pre_succ _ _ _ hi]
    have a := sum_le_sum (rates k hi (by omega))
    rw [sum_const,nsmul_eq_mul] at a
    apply add_le_add (ih (fun j l u => rates j l (by omega)))
    linarith only [a,mul_le_mul_of_nonneg_left (piece n k h hh full hs).2 (dot_pos (T k) y)]

lemma output_upper (hh : 0< h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l l ρ) (sat : Saturates n h A Y)
    (before : highBox n h A R) (table : Bit (Good l l R) 340=true)
    (lo : 660≤ j) (hi : j<1000) (p : i ∈ Ico (cut n j) (cut n (j+1)))
    (jk : j ≤ k) (kl : k<1000) {x : ℕ} (xp : x ∈ Ico (cut n k) (cut n (k+1))) (ix : i< x) :
    RankHigh.delta (mix h ρ Y) x i ≤ dot (scaleUp l R j) (prep (R k))*h := by
  have xn := (index_bounds hh full hs (lo.trans jk) kl xp).1
  have inn := ix.trans xn
  have big := density_high hh full hs before table lo hi p
  obtain ⟨_,_,_,_,_,_,_,_,ex⟩ := before j lo hi i p
  have cz := (rows table k (lo.trans jk) kl).2.2.2.2.2.2
  have f := mul_le_mul_of_nonneg_left (ex k jk kl x xp ix)
    (div_nonneg (sub_nonneg.mpr rate.up) (zero_le_one.trans big))
  have a := mul_le_mul_of_nonneg_right (carry_bound hh full hs rate before table lo hi p (R j).a) (nn (R k).u)
  have b := mul_le_mul_of_nonneg_right (carry_bound hh full hs rate before table lo hi p (R j).b) (nn (R k).v)
  change _ ≤ r (advance l l R j).b*r (R k).u at a
  change _ ≤ r (advance l l R j).c*r (R k).v at b
  have main : ρ+(1-ρ)/density n h A i*(RankHigh.delta A x i/h) ≤ dot (scaleUp l R j) (prep (R k)) := by
    unfold dot at f
    rw [cz,show r 0=0 by norm_num [r]] at f
    change _ ≤ r l*r K + r (advance l l R j).b*r (R k).u+r (advance l l R j).c*r (R k).v
    rw [show r K=1 by norm_num [r,K]]
    linarith only [a,b,rate.high,f]
  rw [copy hh inn sat big x xn]
  apply le_trans _ (mul_le_mul_of_nonneg_right main hh.le)
  have dp := zero_lt_one.trans_le big
  exact le_of_eq (by field_simp <;> ring)

lemma output_floor (hh : 0< h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l l ρ) (sat : Saturates n h A Y)
    (before : highBox n h A R) (table : Bit (Good l l R) 340=true)
    (lo : 660≤ j) (hi : j<1000) (p : i ∈ Ico (cut n j) (cut n (j+1)))
    (jk : j< k) (kl : k<1000) {x : ℕ} (xp : x ∈ Ico (cut n k) (cut n (k+1))) :
    r (floorN l R k) ≤ mix h ρ Y x i := by
  let Z := mix h ρ Y
  have ⟨xl,xu⟩ := mem_Ico.mp xp
  have ix := (mem_Ico.mp p).2.trans_le ((cut_mono n jk).trans xl)
  have xn := (index_bounds hh full hs (lo.trans jk.le) kl xp).1
  have q := (cut_mono n lo).trans (mem_Ico.mp p).1
  let f := fun z => if z< x then RankHigh.delta Z x z else 0
  have b : ∑ z ∈ Ico (cut n 660) (cut n (k+1)), f z ≤ r (dropN l R k) := by
    refine (prefix_sum hh full hs _ _ _ (by omega) _ ?_).trans (preMax l R k)
    intro a al au z zp
    unfold f; split_ifs with e
    · exact output_upper hh full hs rate sat before table al (by omega) zp (by omega) kl xp e
    exact mul_nonneg (dot_pos _ _) hh.le
  rw [← sum_Ico_consecutive _ (q.trans ix.le) xu.le,sum_eq_zero (s:=Ico x (cut n (k+1)))
      (fun z hz => if_neg (Nat.not_lt.mpr (mem_Ico.mp hz).1)),add_zero] at b
  have c : (∑ z ∈ Ico (cut n 660) x,f z) = Z x x - Z x (cut n 660) := by
    have q1 := sum_congr (s₁:=Ico (cut n 660) x) (s₂:=Ico (cut n 660) x) (f:=f) (g:=RankHigh.delta Z x)
      rfl (fun z hz => if_pos (mem_Ico.mp hz).2)
    rw [q1,sum_Ico_eq_sub _ (q.trans ix.le)]
    unfold RankHigh.delta;rw [sum_range_sub (Z x),sum_range_sub (Z x)];ring
  rw [c] at b
  have after := scale_row hh full hs rate before sat table
  obtain ⟨s,g,sh,_,_,_,gb⟩ := after k (lo.trans jk.le) kl x xp
  have same := same_high after (full_mix sat full) (lo.trans jk.le) kl xl xn (le_refl x)
  have z := (edges hh full hs rate sat after (lo.trans jk.le) kl xp).1
  have a := sh.2
  have m := monotone_mix hh rate.nn rate.up sat x xn _ _ q (ix.trans xn).le
  have pos := pos_mix hh rate.nn rate.up sat x i xn (ix.trans xn).le
  unfold RankHigh.delta at a
  unfold Z at b
  unfold floorN
  by_cases u : (post l l R k).G+dropN l R k≤ bot l l R k
  · rw [Nat.sub_sub,r,Nat.cast_sub u,Nat.cast_add]
    unfold r at z gb b
    linarith only [z,gb,b,a,same,m]
  rw [Nat.sub_sub,Nat.sub_eq_zero_of_le (by omega),show r 0=0 by norm_num [r]]
  exact pos

lemma coeff_low (l b : ℕ) (lk : l≤ K) (t s g e : ℕ) :
    r (b*(K-l)*K^2/widthE t s g e)*(RankHigh.wt (r t) (r s) (r g)+r e) ≤ r b*(1-r l) := by
  have a := nat_low (b*(K-l)*K^2) (widthE t s g e)
  unfold widthE width at a ⊢
  simp only [Nat.cast_mul,Nat.cast_sub lk] at a
  unfold r RankHigh.wt K at *
  push_cast at a ⊢
  linarith only [a]

lemma low_carry (hh : 0< h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l l ρ) (before : highBox n h A R) (table : Bit (Good l l R) 340=true)
    (lo : 660≤ j) (hi : j<1000) (p : i ∈ Ico (cut n j) (cut n (j+1))) (b : ℕ) :
    r (b*(K-l)*K^2/major R j) ≤ (1-ρ)/density n h A i*r b := by
  have big := density_high hh full hs before table lo hi p
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (zero_lt_one.trans_le big)).mpr
  rw [mul_comm (1-ρ)]
  exact (mul_le_mul_of_nonneg_left (largeD hh full hs before lo hi p) (nn _)).trans
    ((coeff_low l b rate.uk (right j) (R j).box.u (R j).box.G (upperFee R j)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left rate.high 1) (nn b)))

lemma prod_low (a s : ℕ) : r (a*(4*s^3)/K^3) ≤ r a * (4*(r s)^3) := by
  have e := nat_low (a*(4*s^3)) (K^3)
  unfold r K at *
  push_cast at *
  linarith only [e]

lemma power_mono (hh : 0< h) (rate : Rate l l ρ) (sat : Saturates n h A Y) :
    ∀ x< n, ∀ i< n, 0≤ RankHigh.delta (RankHigh.power (mix h ρ Y)) x i := by
  intro x xn i inn
  exact sub_nonneg.mpr (pow_le_pow_left₀ (pos_mix hh rate.nn rate.up sat x _ xn inn.le)
    (monotone_mix hh rate.nn rate.up sat x xn _ _ (Nat.le_succ i) inn) 4)

lemma lower_step (hh : 0< h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l l ρ) (sat : Saturates n h A Y)
    (before : highBox n h A R) (small : Minor n h A L)
    (table : Bit (Good l l R) 340=true) (check : Bit (test l R L) 340=true) :
    Minor n h (RankHigh.power (mix h ρ Y)) (below l R L) := by
  intro j lo hi i p k jk kl x xp
  have xn := (index_bounds hh full hs (lo.trans jk.le) kl xp).1
  have ix := (mem_Ico.mp p).2.trans_le ((cut_mono n jk).trans (mem_Ico.mp xp).1)
  have inn := ix.trans xn
  have den := density_high hh full hs before table lo hi p
  let Z := mix h ρ Y
  have f := output_floor hh full hs rate sat before table lo hi p jk kl xp
  have y := nn (floorN l R k)
  have mon := monotone_mix hh rate.nn rate.up sat x xn _ _ (Nat.le_succ i) inn
  have a := (chord _ _ (y.trans f) mon).1
  let z := 4*(r (floorN l R k))^3
  have zn : 0≤ z := by unfold z; positivity
  have e : z*(RankHigh.delta Z x i/h) ≤ RankHigh.delta (RankHigh.power Z) x i/h := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y f 3)
        (by norm_num : (0:ℝ)≤4)) (sub_nonneg.mpr mon)).trans a) hh.le
  have dp := zero_lt_one.trans_le den
  have u : ρ+(1-ρ)/density n h A i*dot (L j) (L k) ≤ RankHigh.delta Z x i/h := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (small _ lo hi _ p k jk kl x xp)
      (div_nonneg (sub_nonneg.mpr rate.up) dp.le))) ?_
    unfold Z
    rw [copy hh inn sat den x xn]
    exact le_of_eq (by field_simp <;> ring)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left u zn).trans e)
  have m : r (below l R L j).a*r (below l R L k).u ≤ ρ*z := by
    rw [show r (below l R L j).a=1 by change r K=1;norm_num [r,K],one_mul]
    exact (prod_low _ _).trans (mul_le_mul_of_nonneg_right rate.low zn)
  have g (s t : ℕ) := mul_le_mul (low_carry hh full hs rate before table lo hi p s)
    (prod_low t (floorN l R k)) (nn _) (mul_nonneg
      (div_nonneg (sub_nonneg.mpr rate.up) dp.le) (nn _))
  have b := g (L j).a (L k).u
  have c := g (L j).b (L k).v
  change r (below l R L j).b*r (below l R L k).v ≤ _ at b
  change r (below l R L j).c*r (below l R L k).w ≤ _ at c
  have zero := (rows check k (lo.trans jk.le) kl).2.1
  unfold dot
  rw [zero,show r 0=0 by norm_num [r]]
  unfold z at *
  linarith only [m,b,c]

lemma extract {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] (t : ℕ)
    (e : Bit P t=true) (pq : ∀ i, P i → Q i) : Bit Q t=true := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [Bit,Bool.and_eq_true,decide_eq_true_eq] at e ⊢
    exact ⟨ih e.1,pq _ e.2⟩

lemma upgrade (hh : 0< h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (mono : ∀ x< n, ∀ i< n, 0≤ RankHigh.delta A x i) (box : highBox n h A R) (q : Minor n h A L) :
    highBox n h A (repriced R (charge L)) := by
  intro j lo hi i p
  obtain ⟨s,g,sh,ls,su,bg,gb,_,ex⟩ := box j lo hi i p
  exact ⟨s,g,sh,ls,su,bg,gb,charge_ok hh full hs mono q lo hi p,ex⟩

lemma boost (hh : 0< h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (rate : Rate l l ρ) (sat : Saturates n h A Y)
    (before : highBox n h A R) (small : Minor n h A L) (check : Bit (test l R L) 340=true) :
    highBox n h (RankHigh.power (mix h ρ Y)) (above l R L) ∧
    Minor n h (RankHigh.power (mix h ρ Y)) (below l R L) := by
  have table : Bit (Good l l R) 340=true := extract 340 check (fun i h => h.1)
  have q := lower_step hh full hs rate sat before small table check
  exact ⟨upgrade hh full hs (power_mono hh rate sat) (RankCold.step hh full hs rate sat before table) q,q⟩

lemma raw_rate (t x b e : ℕ) (p : 0< widthE t x b e) :
    r x ≤ r (x*K^3/widthE t x b e+1)*(RankHigh.wt (r t) (r x) (r b)+r e) := by
  have a := nat_high (x*K^3) (widthE t x b e) p
  unfold widthE width r RankHigh.wt K at *
  push_cast at a ⊢
  linarith only [a]

lemma waste_lb (R : Grid) (j : ℕ) :
    1-r (waste R j) ≤ RankHigh.wt (r (left j)) (r (R j).box.l) (r (R j).box.g)+r (R j).fee := by
  have a := nat_high (K^3-minD R j) (K^2) (by decide)
  have b : (↑(K^3) : ℝ) ≤ ↑(K^3-minD R j)+(minD R j:ℝ) := by
    exact_mod_cast (show K^3≤ K^3-minD R j+minD R j by omega)
  unfold waste r RankHigh.wt
  simp only [Nat.cast_add,Nat.cast_one]
  have t : (minD R j:ℝ) = ((left j:ℝ)^2*(R j).box.l+2*(left j:ℝ)*(R j).box.g*100000000+
      (R j).fee*(100000000:ℝ)^2) := by unfold minD widthE width K;push_cast;ring
  rw [t] at b
  unfold K at a b ⊢
  push_cast at a b
  linarith only [a,b]

def loss (n : ℕ) (h : ℝ) (A Y : RankHigh.Profile) (i x : ℕ) :=
  RankHigh.delta Y x i-RankHigh.delta A x i / max 1 (density n h A i)

lemma leftover (hh : 0< h) (sat : Saturates n h A Y) (inn : i< n)
    (before : highBox n h A R) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (lo : 660≤ j) (hi : j<1000) (p : i ∈ Ico (cut n j) (cut n (j+1))) (m : ℕ) (mi : m≤ i) :
    ∑ x ∈ range m,prob h x*loss n h A Y i x ≤ r (waste R j)*h := by
  let D := max 1 (density n h A i)
  have dp : 0< D := zero_lt_one.trans_le (le_max_left _ _)
  have e : h*D = max h (mass n h A i) := by
    unfold D density
    rw [mul_max_of_nonneg _ _ hh.le,mul_one,mul_div_cancel₀ _ hh.ne']
  have pos (x : ℕ) (xn : x< n) : 0≤ loss n h A Y i x := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ dp).mpr
    apply le_of_mul_le_mul_left _ hh
    rw [mul_comm (RankHigh.delta Y x i),← mul_assoc,e]
    exact sat.keep i inn x xn
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (mi.trans inn.le)) (fun x hx _ => mul_nonneg (prob_pos hh x).le (pos _ (mem_range.mp hx)))) ?_
  simp only [loss,mul_sub,← mul_div_assoc,sum_sub_distrib,← sum_div]
  change mass n h Y i-mass n h A i/D ≤ _
  rw [sat.uniform i inn]
  have em : mass n h A i=h*density n h A i := by unfold density;field_simp
  rw [em]
  have u := (waste_lb R j).trans (density_low hh full hs before lo hi p)
  unfold D
  rcases le_total 1 (density n h A i) with b|b
  · rw [max_eq_right b,mul_div_cancel_right₀ _ (zero_lt_one.trans_le b).ne',sub_self]
    exact mul_nonneg (nn _) hh.le
  rw [max_eq_left b,div_one]
  linarith only [mul_le_mul_of_nonneg_right u hh.le]

lemma single (hh : 0< h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (sat : Saturates n h A Y)
    (before : highBox n h A R) (tab : Bit (EndTest R) 340=true)
    (lo : 660≤ j) (hi : j<1000) (p : i ∈ Ico (cut n j) (cut n (j+1))) (m : ℕ) (mi : m≤ i) :
    (∑ x ∈ range m,prob h x*RankHigh.delta (mix h (2/25) Y) x i) ≤
      (point h m^2*r (highU R j)+r (waste R j))*h := by
  obtain ⟨inn,ti,v⟩ := index_bounds hh full hs lo hi p
  obtain ⟨s,g,sh,ls,su,bg,gb,ec,_⟩ := before j lo hi i p
  obtain ⟨sp,ld,_⟩ := rows tab j lo hi
  have lp : 0< r (R j).box.l := by unfold r;positivity
  have s0 := lp.trans_le ls
  have z := upper_ratio (nn _) (s0.trans_le su) (nn _) (nn (rawU R j)) ti hh s0.le su bg
    (nn _) ec (raw_rate _ _ _ _ ld)
  rw [← actual_density hh inn sh] at z
  let D := max 1 (density n h A i)
  have dp : 0< D := zero_lt_one.trans_le (le_max_left _ _)
  have ub : h*s/D≤ h*r (rawU R j) := by
    rw [div_le_iff₀ dp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (nn _))) hh.le
  have a : 2/25+(1-2/25)*r (rawU R j) ≤ r (highU R j) := by
    unfold highU
    simpa only [max_self] using upper_blend (rawU R j) 8000000 8000000 le_rfl (by decide)
      (ρ:=2/25) (by norm_num [r]) (by norm_num [r])
  have b : (∑ x ∈ range m,prob h x*RankHigh.delta (mix h (2/25) Y) x i) ≤
      ∑ x ∈ range m,prob h x*(h*r (highU R j)+(1-2/25)*loss n h A Y i x) := by
    apply sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (prob_pos hh x).le
    rw [diff_mix,loss,sh.1 x ((mem_range.mp hx).trans_le mi)]
    unfold D at ub
    linarith only [ub,mul_le_mul_of_nonneg_left a hh.le]
  apply b.trans
  simp only [mul_add,sum_add_distrib]
  rw [← sum_mul,total]
  have t := leftover hh sat inn before full hs lo hi p m mi
  have c := mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ)≤1-2/25)
  rw [mul_sum] at c
  have k : (∑ x ∈ range m,prob h x*((1-2/25)*loss n h A Y i x)) =
      ∑ x ∈ range m,(1-2/25)*(prob h x*loss n h A Y i x) :=
    sum_congr rfl fun _ _ => by ring
  rw [k]
  linarith only [c,mul_nonneg (nn (waste R j)) hh.le]

lemma two_sums (hh : 0<h) (full : (n:ℝ)*h=1)
    (hs : h ≤ 1/100000000) (p q : ℕ → ℕ) (a : ℝ) (ap : 0 ≤ a) (j : ℕ) (hi : j ≤ 1000) (f : ℕ → ℝ)
    (rates : ∀ k, j ≤ k → k < 1000 → ∀ i ∈ Ico (cut n k) (cut n (k+1)),
      f i ≤ (a*r (p k)+r (q k))*h) :
    (∑ i ∈ Ico (cut n j) n, f i) ≤ (a*r (RankHigh.tail p j)+r (RankHigh.tail q j))*r 100001 := by
  induction hi using Nat.decreasingInduction with
  | self => simp [cut_full,RankHigh.tail,acc,r]
  | of_succ j hj ih =>
    have jm := cut_mono n hj
    rw [cut_full] at jm
    rw [← sum_Ico_consecutive _ (cut_mono n (Nat.le_succ j)) jm]
    have u := sum_le_sum (rates j le_rfl hj)
    rw [sum_const,nsmul_eq_mul] at u
    have b := ih fun k l v => rates k (by omega) v
    have c := mul_le_mul_of_nonneg_left (piece n j h hh full hs).2
      (add_nonneg (mul_nonneg ap (nn (p j))) (nn (q j)))
    rw [add_tail p hj,add_tail q hj]
    linarith only [u,b,c]

lemma waste_bound (lo : 660 ≤ j) (hi : j < 1000)
    (s : RankHigh.tail (waste R) 660*100001*5000 ≤ K^2) :
    r (RankHigh.tail (waste R) j)*r 100001 ≤ 1/5000 := by
  induction j,lo using Nat.le_induction with
  | base =>
    have h := (Nat.cast_le (α:=ℝ)).mpr s
    unfold K at h
    unfold r
    push_cast at h ⊢
    linarith only [h]
  | succ j lo ih =>
    have g := ih (by omega)
    rw [add_tail _ (by omega)] at g
    linarith only [g,mul_nonneg (nn (waste R j)) (nn 100001)]

lemma average (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (sat : Saturates n h A Y)
    (before : highBox n h A R) (tab : Bit (EndTest R) 340=true)
    (s : RankHigh.tail (waste R) 660*100001*5000 ≤ K^2)
    (lo : 660 ≤ j) (hi : j<1000) {m : ℕ} (pm : m ∈ Ico (cut n j) (cut n (j+1))) :
    (∑ x ∈ range m, prob h x*(1-mix h (2/25) Y x m)) ≤
      point h m^2*(r (RankHigh.tail (highU R) j)*r 100001)+1/5000 := by
  have mn := (index_bounds hh full hs lo hi pm).1
  let f (i : ℕ) := if m ≤ i then ∑ x ∈ range m,prob h x*RankHigh.delta (mix h (2/25) Y) x i else 0
  have b := two_sums hh full hs (highU R) (waste R) (point h m^2) (sq_nonneg _) j hi.le f (by
    intro k jk kl i p
    unfold f
    split
    · exact single hh full hs sat before tab (lo.trans jk) kl p m ‹m ≤ i›
    exact mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (nn _)) (nn _)) hh.le)
  rw [← sum_Ico_consecutive _ (mem_Ico.mp pm).1 mn.le, sum_eq_zero
    (s:=Ico (cut n j) m) (fun i hi => if_neg (not_le.mpr (mem_Ico.mp hi).2)),zero_add] at b
  have e : (∑ i ∈ Ico m n, f i) = (∑ x ∈ range m, prob h x*(1-mix h (2/25) Y x m)) := by
    calc
      _ = ∑ i ∈ Ico m n, ∑ x ∈ range m,prob h x*RankHigh.delta (mix h (2/25) Y) x i :=
        sum_congr rfl fun _ hp => if_pos (mem_Ico.mp hp).1
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        rw [← mul_sum,tail_eq (full_mix sat full) mn.le ((mem_range.mp hx).trans mn)]
  rw [e] at b
  linarith only [b,waste_bound lo hi s]

lemma tangent_mean (hh : 0 < h) (m : ℕ) (Z : ℕ → ℝ) (b t : ℝ)
    (bp : 0 ≤ b) (tp : 0 ≤ t) (bt : b ≤ max 0 (1-t))
    (bound : (∑ x ∈ range m, prob h x*(1-Z x)) ≤ point h m^2*t+1/5000) :
    point h m^2*b^2-2/5000 ≤ ∑ x ∈ range m, prob h x*Z x^2 := by
  rcases le_max_iff.mp bt with e|e
  · rw [le_antisymm e bp]
    have p : 0 ≤ ∑ x ∈ range m, prob h x*Z x^2 := sum_nonneg fun x _ =>
      mul_nonneg (prob_pos hh x).le (sq_nonneg _)
    linarith only [p]
  have u : (∑ x ∈ range m, (prob h x*(2*b-b^2) - 2*b*(prob h x*(1-Z x)))) ≤
      ∑ x ∈ range m, prob h x*Z x^2 := by
    apply sum_le_sum
    intro x hx
    linarith only [mul_nonneg (prob_pos hh x).le (sq_nonneg (Z x-b))]
  rw [sum_sub_distrib,← sum_mul,← mul_sum,total] at u
  have v := mul_le_mul_of_nonneg_left e (mul_nonneg (sq_nonneg (point h m)) bp)
  linarith only [u,v,mul_le_mul_of_nonneg_left bound bp,e,tp]

lemma price (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (sat : Saturates n h A Y)
    (before : highBox n h A R) (tab : Bit (EndTest R) 340=true)
    (s : RankHigh.tail (waste R) 660*100001*5000 ≤ K^2)
    (lo : 660 ≤ j) (hi : j<1000) {m : ℕ} (pm : m ∈ Ico (cut n j) (cut n (j+1))) :
    501/1000 ≤ (∑ x ∈ range m, prob h x*(mix h (2/25) Y x m)^2) + (1-point h m) := by
  obtain ⟨_,ti,v⟩ := index_bounds hh full hs lo hi pm
  have a := average hh full hs sat before tab s lo hi pm
  have u := tangent_mean hh m (fun x => mix h (2/25) Y x m) (r (lowZ R j)) _
    (nn _) (mul_nonneg (nn _) (nn _))
    (bot_le _ _ (le_max_left _ _) (le_max_right _ _)) a
  have e : 5014/10000+r (right j) ≤ r (left j)^2*r (lowZ R j)^2+1 := by
    have e := (Nat.cast_le (α:=ℝ)).mpr (rows tab j lo hi).2.2
    unfold K at e
    unfold r
    push_cast at e ⊢
    linarith only [e]
  have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nn _) ti 2) (sq_nonneg (r (lowZ R j)))
  linarith only [e,u,l,hh,v]

lemma cell {m : ℕ} (lo : cut n 660 ≤ m) (hi : m < n) :
    ∃ j, 660 ≤ j ∧ j < 1000 ∧ m ∈ Ico (cut n j) (cut n (j+1)) := by
  have find (k : ℕ) (hk : 660 ≤ k) (hm : m < cut n k) :
      ∃ j, 660 ≤ j ∧ j < k ∧ m ∈ Ico (cut n j) (cut n (j+1)) := by
    induction k,hk using Nat.le_induction with
    | base => omega
    | succ k hk ih =>
      rcases lt_or_ge m (cut n k) with h|h
      · obtain ⟨j,l,u,p⟩ := ih h
        exact ⟨j,l,by omega,p⟩
      exact ⟨k,hk,by omega,mem_Ico.mpr ⟨h,hm⟩⟩
  exact find 1000 (by decide) (by rwa [cut_full])

lemma rateA : Rate 8000000 8000000 (2/25) := by constructor <;> norm_num [r,K]
lemma rateB : Rate 11500000 11500000 (23/200) := by constructor <;> norm_num [r,K]

lemma ok1 : Bit (test 8000000 startRow startRow) 340=true := by decide +kernel
lemma ok2 : Bit (test 11500000 r2 l2) 340=true := by decide +kernel
lemma ok3 : Bit (test 8000000 r3 l3) 340=true := by decide +kernel
lemma ok4 : Bit (EndTest r4) 340=true := by decide +kernel
lemma spare : RankHigh.tail (waste r4) 660*100001*5000 ≤ K^2 := by decide +kernel

end
end RankBoost

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem condorcet_rank_single_boost_high (n : ℕ) (h : ℝ) (hh : 0<h)
    (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (A B C D : RankHigh.Profile)
    (a : RankHigh.Saturates n h (RankHigh.start h) A)
    (b : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h (2/25) A)) B)
    (c : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h (23/200) B)) C)
    (d : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h (2/25) C)) D) :
    ∀ i ∈ Finset.Icc (RankHigh.cut n 660) n, 501/1000 ≤
      (∑ x ∈ Finset.range i, RankHigh.prob h x*(RankCooling.mix h (2/25) D x i)^2)
        + (1-RankHigh.point h i) := by
  obtain ⟨a2,t2⟩ := RankBoost.boost hh full hs RankBoost.rateA a
    (RankCold.base hh full hs) (RankBoost.initLow hh full hs) RankBoost.ok1
  obtain ⟨a3,t3⟩ := RankBoost.boost hh full hs RankBoost.rateB b a2 t2 RankBoost.ok2
  obtain ⟨a4,_⟩ := RankBoost.boost hh full hs RankBoost.rateA c a3 t3 RankBoost.ok3
  intro i hi
  obtain ⟨lo,u⟩ := Finset.mem_Icc.mp hi
  rcases u.eq_or_lt with e|e
  · subst i
    have p : (∑ x ∈ Finset.range n, RankHigh.prob h x*(RankCooling.mix h (2/25) D x n)^2) =
        RankHigh.point h n^2 := by
      rw [← RankHigh.total]
      apply Finset.sum_congr rfl
      intro x hx
      rw [RankCooling.full_mix d full x (Finset.mem_range.mp hx),one_pow,mul_one]
    rw [p,RankHigh.point,full]
    norm_num
  obtain ⟨j,l,v,p⟩ := RankBoost.cell lo e
  exact RankBoost.price hh full hs d a4 RankBoost.ok4 RankBoost.spare l v p
