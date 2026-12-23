import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankRedrawExcess
import AFTD.Kb.GameTheoryEconomics.CondorcetRankConditionalSquare
import AFTD.Kb.GameTheoryEconomics.CondorcetRankHighSaturationObstruction
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# condorcet_rank_adaptive_redraw_gain

Topic: social_choice   Node: f41e63268612

Provenance: helper lemma. OP-4157, IN-2610. A way to pay for a larger second redraw in the shared-pair history of the conditional rank construction. See state/campaigns/condorcet_four_tools/redraw_gain.md. The gain is over the basic .527 price for mixtures of conditionally independent copies.

On at least one million equal rank bins take a shared maximum x of two independent uniforms. Start from the conditional law of the maximum of x and two private uniforms. Apply any pure uniform response satisfying RankHigh.Saturates, so in each bin the conditional output increment times the larger of the unconditional input mass and the uniform bin mass is at least the conditional input increment times the uniform bin mass. Replace the result by an independent uniform with probability .08. The maximum of four such outputs independent given x has sum of bin masses each clipped at the uniform bin mass at least .5405.
-/

open Finset
set_option maxHeartbeats 4400000
set_option maxRecDepth 5000
namespace RankGain
noncomputable section
variable {n m i x : ℕ} {h : ℝ} {Y : RankHigh.Profile}
def Z (h : ℝ) (Y : RankHigh.Profile) := RankCooling.mix h (2/25) Y
def f (z : ℝ) := 1-z+z^4

lemma localize (hh : 0<h) (full : (n:ℝ)*h=1)
    (sat : RankHigh.Saturates n h (RankHigh.start h) Y) (mn : m ≤ n)
    (hi : ∀ i ∈ Ico m n, h ≤ RankHigh.mass n h (RankHigh.power (Z h Y)) i) :
    ∃ q : ℕ → ℝ, (∀ x<n, 0 ≤ q x ∧ q x ≤ Z h Y x m) ∧
      ∑ x ∈ range n, RankHigh.prob h x*f (q x) ≤
        ∑ i ∈ range n, min h (RankHigh.mass n h (RankHigh.power (Z h Y)) i) := by
  let W := Z h Y
  let D := RankHigh.mass n h (RankHigh.power W)
  let p (i : ℕ) : ℝ := if D i < h then 1 else 0
  let q (x : ℕ) := ∑ i ∈ range n, RankHigh.delta W x i * p i
  have p01 (i : ℕ) (_ : i<n) : 0 ≤ p i ∧ p i ≤ 1 := by unfold p; split <;> norm_num
  have pos (x : ℕ) (xn : x<n) (i : ℕ) (il : i ≤ n) : 0 ≤ W x i :=
    RankCooling.pos_mix hh (by norm_num) (by norm_num) sat x i xn il
  have mono (x : ℕ) (xn : x<n) (i : ℕ) (il : i<n) : W x i ≤ W x (i+1) :=
    RankCooling.monotone_mix hh (by norm_num) (by norm_num) sat x xn i (i+1) (Nat.le_succ _) il
  have zero (x : ℕ) (xn : x<n) : W x 0=0 := by
    have z := RankCooling.cdf_average (ρ:=2/25) sat full (i:=0) (Nat.zero_le n)
    have a := single_le_sum (f:=fun y => RankHigh.prob h y*W y 0)
      (fun y hy => mul_nonneg (RankHigh.prob_pos hh y).le (pos _ (mem_range.mp hy) _ (Nat.zero_le _)))
      (mem_range.mpr xn)
    have b : RankHigh.prob h x*W x 0 ≤ 0 := by
      refine a.trans ?_
      exact le_of_eq (z.trans (by simp [RankHigh.point]))
    exact le_antisymm (nonpos_of_mul_nonpos_right b (RankHigh.prob_pos hh x)) (pos _ xn _ (Nat.zero_le _))
  have nonneg (x : ℕ) (xn : x<n) : 0 ≤ q x :=
    sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr (mono _ xn i (mem_range.mp hi))) (p01 _ (mem_range.mp hi)).1
  have bound (x : ℕ) (xn : x<n) : q x ≤ W x m := by
    unfold q
    rw [← sum_range_add_sum_Ico _ mn, sum_eq_zero (s:=Ico m n)
      (fun i ii => by have hi' : h ≤ D i := hi i ii; simp [p,not_lt.mpr hi']),add_zero]
    refine le_trans (b:=∑ i ∈ range m, (W x (i+1)-W x i)) ?_ ?_
    · refine sum_le_sum fun i ii => ?_
      have il := (mem_range.mp ii).trans_le mn
      exact mul_le_of_le_one_right (sub_nonneg.mpr (mono x xn i il)) (p01 i il).2
    rw [sum_range_sub,zero x xn,sub_zero]
  have quart (x : ℕ) (xn : x<n) :
      q x^4 ≤ ∑ i ∈ range n, RankHigh.delta (RankHigh.power W) x i*p i := by
    have t : q x^2 ≤ ∑ i ∈ range n, (W x (i+1)^2-W x i^2)*p i :=
      condorcet_rank_conditional_square n (W x) p (zero x xn) (mono x xn) p01
    have z := condorcet_rank_conditional_square n (fun i => W x i^2) p
      (by rw [zero x xn];norm_num) (fun i il => pow_le_pow_left₀ (pos x xn i il.le) (mono _ xn i il) 2) p01
    have b := (pow_le_pow_left₀ (sq_nonneg _) t 2).trans z
    simpa only [← pow_mul,show 2*2=4 by decide,RankHigh.power,RankHigh.delta] using b
  refine ⟨q, fun x xn => ⟨nonneg x xn,bound x xn⟩,?_⟩
  have swap (P : RankHigh.Profile) :
      ∑ x ∈ range n, RankHigh.prob h x*(∑ i ∈ range n, RankHigh.delta P x i*p i) =
      ∑ i ∈ range n, RankHigh.mass n h P i*p i := by
    simp only [RankHigh.mass,mul_sum,Finset.sum_mul,← mul_assoc]
    rw [sum_comm]
  have a : ∑ x ∈ range n, RankHigh.prob h x*q x = ∑ i ∈ range n, h*p i := by
    rw [show (∑ x ∈ range n, RankHigh.prob h x*q x)=_ from swap W]
    exact sum_congr rfl fun i ii => by
      rw [show RankHigh.mass n h W i=h from RankCooling.uniform_mix sat full (mem_range.mp ii)]
  have b : ∑ x ∈ range n, RankHigh.prob h x*(q x)^4 ≤ ∑ i ∈ range n, D i*p i :=
    le_trans (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (quart x (mem_range.mp hx))
      (RankHigh.prob_pos hh x).le) (swap (RankHigh.power W)).le
  have tot := RankHigh.total h n
  rw [RankHigh.point,full,one_pow] at tot
  have eq : (∑ i ∈ range n, min h (D i)) =
      1-(∑ i ∈ range n, h*p i)+(∑ i ∈ range n, D i*p i) := by
    have t : (∑ _i ∈ range n, h) = 1 := by simpa [sum_const] using full
    rw [← t,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold p
    split_ifs with h1
    · rw [min_eq_right h1.le]; ring
    rw [min_eq_left (le_of_not_gt h1)]; ring
  change _ ≤ ∑ i ∈ range n, min h (D i)
  simp only [f,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,tot,a,eq]
  exact add_le_add le_rfl b
end
end RankGain

open Finset
set_option maxHeartbeats 3800000
namespace RankGain
noncomputable section
variable {t v h : ℝ}
def low (t : ℝ) := 1/2*(1/t-1)
def smooth (t v : ℝ) := 1/(t^2+v^2)
def atom (t v : ℝ) := v^2/((t+v)*(t^2+v^2))

lemma rough (ht : 63699/100000 ≤ t) (hh : 0<h) (hs : h ≤ 1/1000000)
    (hv : v=t+h) :
    999999/1000000*(low t-low v) ≤ h*smooth t v ∧ h*smooth t v ≤ low t-low v ∧
    1/(4*v) ≤ atom t v ∧ atom t v ≤ 3926/10000 ∧
    4924/10000 ≤ t^2*(2/25+(23/25)*smooth t v) ∧
    46/100 ≤ (t+v)*((2/25)*h+(23/25)*atom t v) ∧
    7087/10000 ≤ (2/25)*t+(23/25)*(1-low t) := by
  have pt : 0<t := by linarith
  have tv : t ≤ v := by linarith
  have pv := pt.trans_le tv
  have t2 := pow_le_pow_left₀ (by norm_num) ht 2
  have tt := mul_le_mul_of_nonneg_left tv pt.le
  have tv2 := pow_le_pow_left₀ pt.le tv 2
  have v2 : v^2 ≤ (100001/100000)^2*t^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ pv.le (by linarith) 2
  have e : low t-low v=h/(2*t*v) := by unfold low; field_simp;linarith only [hv]
  have uv : (t+v)*(t^2+v^2) ≤ 4*v*v^2 := by
    linarith only [mul_le_mul (add_le_add tv le_rfl) (add_le_add tv2 le_rfl)
      (by positivity : 0 ≤ t^2+v^2) (by positivity : 0 ≤ v+v)]
  have st : 4*t*t^2 ≤ (t+v)*(t^2+v^2) := by
    linarith only [mul_le_mul (add_le_add le_rfl tv) (add_le_add le_rfl tv2)
      (by positivity : 0 ≤ t^2+t^2) (by positivity : 0 ≤ t+v)]
  have ratio : 49499/100000 ≤ t^2*smooth t v := by
    unfold smooth
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [v2,t2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [e]
    unfold smooth
    field_simp
    have z : (v-t)^2 ≤ (1/1000000)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith only [z,tt,t2]
  · rw [e]
    unfold smooth
    field_simp
    linarith only [sq_nonneg (v-t)]
  · unfold atom
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [uv]
  · unfold atom
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [v2,st,sq_nonneg t,mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
  · have rate : 49999/100000 ≤ t^2*smooth t v := by
      unfold smooth
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [v2,t2]
    linarith only [rate,t2]
  · have mul : 1/2 ≤ (t+v)*atom t v := by
      unfold atom
      rw [← mul_div_assoc]
      field_simp
      linarith only [tv2]
    linarith only [mul,mul_nonneg (add_nonneg pt.le pv.le) hh.le]
  have comp : 1/t ≤ 1/(63699/100000) := one_div_le_one_div_of_le (by norm_num) ht
  unfold low
  linarith only [ht,comp]

lemma tangent (z u : ℝ) : 1-3*u^4-(1-4*u^3)*z ≤ f z := by
  unfold f
  linarith only [mul_nonneg (sq_nonneg (z-u))
    (show 0 ≤ z^2+2*z*u+3*u^2 by linarith only [sq_nonneg (z+u),sq_nonneg u])]
lemma base_f (z : ℝ) (p : 0 ≤ z) : 5274/10000 ≤ f z := by
  linarith only [tangent z (63/100),p]

lemma angle (z c : ℝ) (p : 0<z) (k : 0<c) :
    (3*c^2-z^2)/(2*c^3) ≤ 1/z := by
  rw [div_le_div_iff₀ (by positivity) p]
  linarith only [show 0 ≤ (z-c)^2*(z+2*c) by positivity]

def gain (z u y : ℝ) :=
  1-3*u^4-(1-4*u^3)*(1430961/1000000-69/100*((3*z^2-y)/(2*z^3)))-5274/10000

lemma line (z u y : ℝ) :
    gain z u y = gain z u 0 - ((1-4*u^3)*(69/100)/(2*z^3))*y := by
  unfold gain
  ring

lemma part_gain (z u q : ℝ) (zp : 0<z) (up : 4*u^3 ≤ 1)
    (vp : 0<v) (qv : q ≤ 1430961/1000000-69/100*(1/v)) :
    gain z u (v^2) ≤ f q-5274/10000 := by
  unfold gain
  have e := qv.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (angle v z vp zp) (by norm_num : (0:ℝ) ≤ 69/100)) _)
  linarith only [tangent q u, mul_le_mul_of_nonneg_left e (sub_nonneg.mpr up)]

end
end RankGain

open Finset
set_option maxHeartbeats 5100000
set_option maxRecDepth 5000
namespace RankGain
noncomputable section
def exCost (h : ℝ) (q : ℕ → ℝ) (j : ℕ) := ∑ x ∈ range j, RankHigh.prob h x*(f (q x)-5274/10000)
variable {n : ℕ} {h : ℝ} {q : ℕ → ℝ}

lemma from_prefix (a b : ℕ) (ab : a ≤ b) :
    ∑ x ∈ Ico a b, RankHigh.prob h x = RankHigh.point h b^2-RankHigh.point h a^2 := by
  rw [sum_Ico_eq_sub _ ab,RankHigh.total,RankHigh.total]

lemma second_moment (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/1000000)
    (a b : ℕ) (ab : a ≤ b) (bn : b ≤ n) :
    ∑ x ∈ Ico a b, RankHigh.prob h x*RankHigh.point h (x+1)^2 ≤
      (RankHigh.point h b^2-RankHigh.point h a^2)*
        ((RankHigh.point h a^2+RankHigh.point h b^2)/2+1/1000000) := by
  let G (x : ℕ) := RankHigh.point h x^4/2+RankHigh.point h x^2/1000000
  have e : (∑ x ∈ Ico a b, (G (x+1)-G x)) = G b-G a := by
    rw [sum_Ico_eq_sub _ ab,sum_range_sub G,sum_range_sub G]
    ring
  refine le_trans (b:=∑ x ∈ Ico a b, (G (x+1)-G x)) (sum_le_sum ?_) ?_
  · intro x hx
    have t : RankHigh.point h (x+1) ≤ 1 := by
      rw [← full]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((mem_Ico.mp hx).2.trans_le bn :
        x+1 ≤ n)) hh.le
    have d : RankHigh.prob h x ≤ 2/1000000 := by
      rw [RankHigh.prob,RankHigh.point_step]
      rw [RankHigh.point_step] at t
      linarith only [mul_le_mul_of_nonneg_right t hh.le,sq_nonneg h,hs]
    have g := mul_le_mul_of_nonneg_left d (RankHigh.prob_pos hh x).le
    unfold RankHigh.prob at g ⊢
    unfold G
    linarith only [g]
  rw [e]
  unfold G
  exact le_of_eq (by ring)

lemma piece (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/1000000)
    (control : ∀ x ∈ Ico (RankHigh.cut n 637) n,
        q x ≤ 1430961/1000000-69/100*(1/RankHigh.point h (x+1)))
    (a b : ℕ) (z u g : ℝ)
    (ma : 637 ≤ a) (ab : a ≤ b) (bn : b ≤ 1000)
    (zp : 0<z) (up : 4*u^3 ≤ 1)
    (p1 : 0 ≤ gain z u ((((a:ℝ)/1000)^2+((b:ℝ)/1000)^2)/2+1/1000000))
    (p2 : g ≤ (((b:ℝ)/1000-1/1000000)^2-((a:ℝ)/1000)^2)*
      gain z u ((((a:ℝ)/1000)^2+((b:ℝ)/1000)^2)/2+1/1000000)) :
    g ≤ exCost h q (RankHigh.cut n b)-exCost h q (RankHigh.cut n a) := by
  let A := RankHigh.cut n a
  let B := RankHigh.cut n b
  have hl : A ≤ B := RankHigh.cut_mono _ ab
  have hb : B ≤ n := (RankHigh.cut_mono n bn).trans (RankHigh.cut_full n).le
  let t := RankHigh.point h A
  let v := RankHigh.point h B
  let w := ((a:ℝ)/1000)^2
  let y := ((b:ℝ)/1000)^2
  let mid := (w+y)/2+1/1000000
  have ta : t^2 ≤ w :=
    pow_le_pow_left₀ (RankHigh.point_nn hh _) (RankHigh.position n h hh full a).2 2
  have vb : v^2 ≤ y :=
    pow_le_pow_left₀ (RankHigh.point_nn hh _) (RankHigh.position n h hh full b).2 2
  have vl : ((b:ℝ)/1000-1/1000000)^2 ≤ v^2 := by
    have l := Nat.cast_le (α:=ℝ) |>.mpr (ma.trans ab)
    push_cast at l
    apply pow_le_pow_left₀ (by linarith only [l]) _ 2
    exact (sub_le_sub_left hs _).trans (RankHigh.position n h hh full b).1
  have ee : 0 ≤ v^2-t^2 := sub_nonneg.mpr (pow_le_pow_left₀ (RankHigh.point_nn hh _)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hh.le) 2)
  have mom := (second_moment hh full hs A B hl hb).trans (mul_le_mul_of_nonneg_left
    (show (t^2+v^2)/2+1/1000000 ≤ mid by unfold mid;linarith only [ta,vb]) ee)
  have rate := div_nonneg (mul_nonneg (sub_nonneg.mpr up)
    (by norm_num : (0:ℝ) ≤ 69/100)) (by positivity : 0 ≤ 2*z^3)
  refine le_trans (p2.trans (mul_le_mul_of_nonneg_right (sub_le_sub vl ta) p1)) ?_
  unfold exCost
  rw [← sum_Ico_eq_sub _ hl]
  refine le_trans (b:=∑ x ∈ Ico A B, RankHigh.prob h x*gain z u (RankHigh.point h (x+1)^2)) ?_
    (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (part_gain z u (q x) zp up
      (by unfold RankHigh.point;positivity) (control x (mem_Ico.mpr
        ⟨(RankHigh.cut_mono _ ma).trans (mem_Ico.mp hx).1,(mem_Ico.mp hx).2.trans_le hb⟩)))
      (RankHigh.prob_pos hh x).le)
  let c := (1-4*u^3)*(69/100)/(2*z^3)
  change (v^2-t^2)*gain z u mid ≤ _
  have d : (∑ x ∈ Ico A B, RankHigh.prob h x*gain z u (RankHigh.point h (x+1)^2)) =
      (v^2-t^2)*gain z u 0 - c*(∑ x ∈ Ico A B, RankHigh.prob h x*RankHigh.point h (x+1)^2) := by
    change _ = (RankHigh.point h B^2-RankHigh.point h A^2)*_ - _
    rw [← from_prefix A B hl,Finset.sum_mul,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [line z u (RankHigh.point h (x+1)^2)]
    unfold c; ring
  rw [d,line z u mid]
  unfold c
  linarith only [mul_le_mul_of_nonneg_left mom rate]

lemma price (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/1000000)
    (qn : ∀ x<n, 0 ≤ q x)
    (control : ∀ x ∈ Ico (RankHigh.cut n 637) n,
        q x ≤ 1430961/1000000-69/100*(1/RankHigh.point h (x+1))) :
    5405/10000 ≤ ∑ x ∈ range n, RankHigh.prob h x*f (q x) := by
  have bn := (RankHigh.cut_mono n (show 835 ≤ 1000 by decide)).trans (RankHigh.cut_full n).le
  have mn := (RankHigh.cut_mono n (show 637 ≤ 1000 by decide)).trans (RankHigh.cut_full n).le
  have a : 0 ≤ exCost h q (RankHigh.cut n 637) :=
    sum_nonneg fun x hx => mul_nonneg (RankHigh.prob_pos hh x).le
      (sub_nonneg.mpr (base_f _ (qn x ((mem_range.mp hx).trans_le mn))))
  have b : exCost h q (RankHigh.cut n 835) ≤ exCost h q n :=
    sum_le_sum_of_subset_of_nonneg (range_mono bn) fun x hx _ =>
      mul_nonneg (RankHigh.prob_pos hh x).le (sub_nonneg.mpr (base_f _ (qn x (mem_range.mp hx))))
  have eq : exCost h q n = (∑ x ∈ range n, RankHigh.prob h x*f (q x))-5274/10000 := by
    simp only [exCost,mul_sub,sum_sub_distrib,← Finset.sum_mul,RankHigh.total]
    rw [RankHigh.point,full,one_pow,one_mul]
  have r0 := piece hh full hs control 637 670 (6538/10000) (375/1000) (50471/10000000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num [gain]) (by norm_num [gain])
  have r1 := piece hh full hs control 670 703 (6867/10000) (426/1000) (35986/10000000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num [gain]) (by norm_num [gain])
  have r2 := piece hh full hs control 703 736 (7197/10000) (472/1000) (23794/10000000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num [gain]) (by norm_num [gain])
  have r3 := piece hh full hs control 736 769 (7527/10000) (514/1000) (14050/10000000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num [gain]) (by norm_num [gain])
  have r4 := piece hh full hs control 769 802 (7857/10000) (552/1000) (6845/10000000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num [gain]) (by norm_num [gain])
  have r5 := piece hh full hs control 802 835 (8187/10000) (588/1000) (2222/10000000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num [gain]) (by norm_num [gain])
  linarith only [a,b,eq,r0,r1,r2,r3,r4,r5]
end
end RankGain

open Finset
set_option maxHeartbeats 5100000
set_option maxRecDepth 4600
namespace RankGain
noncomputable section
variable {n i x : ℕ} {h : ℝ} {Y : RankHigh.Profile}

lemma high_t (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/1000000)
    (ix : RankHigh.cut n 637 ≤ i) : 63699/100000 ≤ RankHigh.point h i := by
  have e := (RankHigh.position n h hh full 637).1
  push_cast at e
  exact le_trans (le_trans (by linarith only [hs]) e) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ix) hh.le)

lemma initial_row (h : ℝ) (n i : ℕ) :
    RankHigh.matchesRow n i h (RankHigh.start h) (2*RankHigh.point h i+h) (RankHigh.point h (i+1)^2) := by
  intro x _
  unfold RankHigh.delta RankHigh.start
  rw [RankHigh.point_step]
  split_ifs <;> first | ring1 | omega

lemma first_row (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/1000000)
    (sat : RankHigh.Saturates n h (RankHigh.start h) Y)
    (lo : RankHigh.cut n 637 ≤ i) (inn : i<n) :
    RankHigh.matchesRow n i h Y (smooth (RankHigh.point h i) (RankHigh.point h (i+1)))
      (atom (RankHigh.point h i) (RankHigh.point h (i+1))) := by
  let t := RankHigh.point h i
  let v := RankHigh.point h (i+1)
  have ht : 63699/100000 ≤ t := high_t hh full hs lo
  have t0 : 0<t := by linarith
  have eq : v=t+h := RankHigh.point_step _ _
  have tv : t ≤ v := by linarith
  have v0 := t0.trans_le tv
  have e : RankHigh.mass n h (RankHigh.start h) i = h*((t+v)*(t^2+v^2)) := by
    rw [RankHigh.mass_eq inn (initial_row h n i)]
    change h*RankHigh.den t h (2*t+h) (v^2) = _
    rw [eq,RankHigh.den]
    ring
  have p : h ≤ RankHigh.mass n h (RankHigh.start h) i := by
    rw [e]
    refine le_mul_of_one_le_right hh.le (le_trans ?_ (mul_le_mul (add_le_add ht (ht.trans tv))
      (add_le_add (pow_le_pow_left₀ (by norm_num) ht 2) (pow_le_pow_left₀ (by norm_num) (ht.trans tv) 2))
      (by norm_num) (by positivity)))
    norm_num
  intro x xn
  have a := RankHigh.exact_copy hh sat inn p x xn
  rw [initial_row h n i _ xn,e] at a
  have b := (mul_left_cancel₀ hh.ne' (show
      h*(if x < i then h*(2*t+h) else if x=i then v^2 else 0) =
        h*((t+v)*(t^2+v^2)*RankHigh.delta Y x i) by rw [← mul_assoc];exact a))
  change RankHigh.delta Y x i = if x < i then h*smooth t v else if x=i then atom t v else 0
  have k : 0 < t^2+v^2 := by positivity
  split_ifs at b ⊢
  · apply mul_left_cancel₀ (show (t+v)*(t^2+v^2) ≠ 0 by positivity)
    rw [← b]
    unfold smooth
    field_simp
    <;> linarith only [eq]
  · unfold atom
    exact (eq_div_iff (by positivity)).mpr (by linarith only [b])
  exact (mul_eq_zero.mp b.symm).resolve_left (by positivity)

lemma tail_bounds (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/1000000)
    (sat : RankHigh.Saturates n h (RankHigh.start h) Y)
    (lo : RankHigh.cut n 637 ≤ i) (inn : i≤n) (xi : x < i) :
    999999/1000000*low (RankHigh.point h i) ≤ 1-Y x i ∧
      1-Y x i ≤ low (RankHigh.point h i) := by
  have xn := xi.trans_le inn
  have claim (j : ℕ) (jp : j ∈ Ico i n) :
      999999/1000000*(low (RankHigh.point h j)-low (RankHigh.point h (j+1))) ≤ RankHigh.delta Y x j ∧
      RankHigh.delta Y x j ≤ low (RankHigh.point h j)-low (RankHigh.point h (j+1)) := by
    obtain ⟨ij,jn⟩ := mem_Ico.mp jp
    have l := lo.trans ij
    rw [first_row hh full hs sat l jn x xn,if_pos (xi.trans_le ij)]
    have r := rough (high_t hh full hs l) hh hs (RankHigh.point_step h j)
    exact ⟨r.1,r.2.1⟩
  have l := sum_le_sum (s:=Ico i n) (fun j jp => (claim j jp).1)
  have u := sum_le_sum (s:=Ico i n) (fun j jp => (claim j jp).2)
  have e : (∑ j ∈ Ico i n, (low (RankHigh.point h j)-low (RankHigh.point h (j+1)))) =
      low (RankHigh.point h i) := by
    let L := fun j => low (RankHigh.point h j)
    have z : L n=0 := by unfold L low RankHigh.point;rw [full];norm_num
    change (∑ j ∈ Ico i n, (L j-L (j+1)))=L i
    have u : (∑ j ∈ Ico i n, (L (j+1)-L j))=L n-L i := by
      rw [sum_Ico_eq_sub _ inn,sum_range_sub L,sum_range_sub L];ring
    have d := congrArg Neg.neg u
    simpa only [← sum_neg_distrib,neg_sub,z,sub_zero] using d
  rw [← mul_sum,e,RankHigh.tail_eq sat inn xn] at l
  rw [e,RankHigh.tail_eq sat inn xn] at u
  exact ⟨l,u⟩

lemma high_level (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/1000000)
    (sat : RankHigh.Saturates n h (RankHigh.start h) Y)
    (lo : RankHigh.cut n 637 ≤ i) (inn : i≤n) (xi : x < i) :
    7087/10000 ≤ Z h Y x i := by
  have a := (tail_bounds hh full hs sat lo inn xi).2
  have b := (rough (high_t hh full hs lo) hh hs (RankHigh.point_step h i)).2.2.2.2.2.2
  unfold Z RankCooling.mix
  linarith only [a,b]

lemma high_cut (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/1000000)
    (sat : RankHigh.Saturates n h (RankHigh.start h) Y)
    (lo : RankHigh.cut n 637 ≤ i) (inn : i<n) :
    Z h Y i (RankHigh.cut n 637) ≤ 1430961/1000000-69/100*(1/RankHigh.point h (i+1)) := by
  have a := (tail_bounds hh full hs sat (lo.trans (Nat.le_succ i)) inn (Nat.lt_succ_self i)).1
  have b := (rough (high_t hh full hs lo) hh hs (RankHigh.point_step h i)).2.2.1
  have lc := (RankHigh.position n h hh full 637).2
  push_cast at lc
  have m : Y i (RankHigh.cut n 637) ≤ Y i i := by
    have t := RankCooling.monotone_mix (ρ:=0) hh (by norm_num) (by norm_num) sat i inn _ _ lo inn.le
    simpa [RankCooling.mix] using t
  have t := first_row hh full hs sat lo inn i inn
  rw [if_neg (lt_irrefl i),if_pos rfl,RankHigh.delta] at t
  have g := high_t hh full hs (lo.trans (Nat.le_succ i))
  have p : 0 < RankHigh.point h (i+1) := by linarith only [g]
  have u := one_div_le_one_div_of_le (by norm_num) g
  rw [show 1/(4*RankHigh.point h (i+1))=(1/4)*(1/RankHigh.point h (i+1)) by field_simp] at b
  unfold Z RankCooling.mix
  unfold low at a
  linarith only [a,b,lc,m,t,u]
end
end RankGain

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 4900
namespace RankGain
noncomputable section
variable {n i x : ℕ} {h : ℝ} {Y : RankHigh.Profile}

lemma payoff (a b c z : ℝ) (p : b ≤ a) (e : c ≤ b)
    (k : z ≤ a-b) (j : 0 ≤ c) (w : 0 ≤ z) :
    4*c^3*z ≤ a^4-b^4 := by
  have m := RankCooling.chord b a (j.trans e) p
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j e 3) (by norm_num : (0:ℝ) ≤ 4))
    k w (by have := j.trans e;positivity)).trans m.1

lemma high_density (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/1000000)
    (sat : RankHigh.Saturates n h (RankHigh.start h) Y)
    (lo : RankHigh.cut n 637 ≤ i) (inn : i<n) :
    h ≤ RankHigh.mass n h (RankHigh.power (Z h Y)) i := by
  let t := RankHigh.point h i
  let v := RankHigh.point h (i+1)
  let p := 2/25+(23/25)*smooth t v
  let g := (2/25)*h+(23/25)*atom t v
  let W := Z h Y
  let H (x : ℕ) := RankHigh.delta (RankHigh.power W) x i
  have mono (x : ℕ) (xn : x<n) : W x i ≤ W x (i+1) :=
    RankCooling.monotone_mix hh (by norm_num) (by norm_num) sat x xn i (i+1) (Nat.le_succ _) inn
  have pos (x : ℕ) (xn : x<n) : 0 ≤ W x i :=
    RankCooling.pos_mix hh (by norm_num) (by norm_num) sat x i xn inn.le
  have rv : v=t+h := RankHigh.point_step _ _
  have tv := high_t hh full hs lo
  have u : 0 ≤ t := RankHigh.point_nn hh _
  have g0 : 0 ≤ v := RankHigh.point_nn hh _
  obtain ⟨_,_,_,atom_le,P,G,_⟩ := rough tv hh hs rv
  change 4924/10000 ≤ t^2*p at P
  change 46/100 ≤ (t+v)*g at G
  have row := first_row hh full hs sat lo inn
  have pl : 0 ≤ p := by unfold p smooth; positivity
  have first : t^2*(4*(7087/10000)^3*(h*p)) ≤ ∑ x ∈ range i, RankHigh.prob h x*H x := by
    unfold t
    rw [← RankHigh.total,Finset.sum_mul]
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (RankHigh.prob_pos hh x).le
    have xl := mem_range.mp hx
    have xn := xl.trans inn
    refine payoff _ _ _ _ (mono _ xn) (high_level hh full hs sat lo inn.le xl) ?_ (by norm_num)
      (mul_nonneg hh.le pl)
    change _ ≤ RankHigh.delta W x i
    unfold W Z
    rw [RankCooling.diff_mix,row _ xn,if_pos xl]
    unfold p t v
    exact le_of_eq (by ring)
  have gap : RankHigh.delta W i i = g := by
    unfold W Z
    rw [RankCooling.diff_mix,row _ inn,if_neg (lt_irrefl i),if_pos rfl]
    unfold g t v
    ring
  have b : 7087/10000 ≤ W i (i+1) :=
    high_level hh full hs sat (lo.trans (Nat.le_succ i)) inn (Nat.lt_succ_self i)
  have c : 3474/10000 ≤ W i i := by
    unfold RankHigh.delta g at gap
    linarith only [b,gap,hs,atom_le]
  have a : g*RankHigh.cub (7087/10000) (3474/10000) ≤ H i := by
    unfold H RankHigh.delta RankHigh.power
    unfold RankHigh.delta at gap
    rw [RankHigh.pow_cub,gap]
    exact mul_le_mul_of_nonneg_left (RankHigh.mono_cub (by norm_num) (by norm_num) b c)
      (gap ▸ sub_nonneg.mpr (mono i inn))
  have w : RankHigh.prob h i = h*(t+v) := by
    change v^2-t^2=h*(t+v)
    rw [rv];ring
  have second := mul_le_mul_of_nonneg_left a (RankHigh.prob_pos hh i).le
  rw [w] at second
  have tail : 0 ≤ ∑ x ∈ Ico (i+1) n, RankHigh.prob h x*H x :=
    sum_nonneg fun x hx => mul_nonneg (RankHigh.prob_pos hh x).le
      (sub_nonneg.mpr (pow_le_pow_left₀ (pos x (mem_Ico.mp hx).2) (mono x (mem_Ico.mp hx).2) 4))
  change h ≤ ∑ x ∈ range n, RankHigh.prob h x*H x
  rw [← sum_range_add_sum_Ico _ (show i+1 ≤ n from inn),sum_range_succ,w]
  unfold RankHigh.cub at second
  linarith only [first,second,tail,mul_le_mul_of_nonneg_right P hh.le,
    mul_le_mul_of_nonneg_right G hh.le,hh]
end
end RankGain

theorem condorcet_rank_adaptive_redraw_gain (n : ℕ) (h : ℝ)
    (hh : 0 < h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/1000000)
    (Y : RankHigh.Profile) (sat : RankHigh.Saturates n h (RankHigh.start h) Y) :
    5405/10000 ≤ ∑ i ∈ Finset.range n, min h
      (RankHigh.mass n h (RankHigh.power (RankCooling.mix h (2/25) Y)) i) := by
  have mn := (RankHigh.cut_mono n (show 637 ≤ 1000 by decide)).trans (RankHigh.cut_full n).le
  obtain ⟨q,band,cost⟩ := RankGain.localize hh full sat mn (fun i hi =>
    RankGain.high_density hh full hs sat (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)
  exact (RankGain.price hh full hs (q:=q) (fun x xn => (band x xn).1)
    (fun x hx => (band x (Finset.mem_Ico.mp hx).2).2.trans
      (RankGain.high_cut hh full hs sat (Finset.mem_Ico.mp hx).1 (Finset.mem_Ico.mp hx).2))).trans cost
