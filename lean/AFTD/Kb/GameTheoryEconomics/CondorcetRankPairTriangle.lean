import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankSingleBoostHigh
import AFTD.Kb.GameTheoryEconomics.CondorcetRankHighSaturationObstruction
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# condorcet_rank_pair_triangle

Topic: social_choice   Node: 8cc840469452

Provenance: helper lemma. OP-4157, IN-2651. Four-seat opposition as in https://hexagonmath.org/pdf/2611.00898v1 and the lottery approach in https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/common_slices.md.

For a shared pair and a conditional profile Z on n equal bins with n at least 100 million, suppose at the .63 cutoff each relevant row reaches .5742. Assume the indicated upper profile and increment bounds below .63 with allowed excess 10 times the positive part of the rank minus .62, and the indicated lower bounds from .63 to .66. If clipped mass above .66 falls short of the uniform tail by at most .00024, then both total clipped mass and each cutoff price are at least .5001.
-/

open Finset RankHigh
namespace RankTriangle
noncomputable section
set_option maxHeartbeats 1600000

variable {n i m : ℕ} {h : ℝ} {Z : RankHigh.Profile}

def joint (h : ℝ) (Z : RankHigh.Profile) (i : ℕ) :=
  ∑ x ∈ range i, prob h x*(Z x i)^2
def due (t : ℝ) := 5*(max 0 (t-62/100))^2
def pay (h : ℝ) (G : ℕ → ℝ) (i : ℕ) := min h (G (i+1)-G i)

lemma split_joint (h : ℝ) (Z : RankHigh.Profile) (i : ℕ) :
    joint h Z (i+1)-joint h Z i =
    (∑ x ∈ range i, prob h x*((Z x (i+1))^2-(Z x i)^2)) + prob h i*(Z i (i+1))^2 := by
  simp only [joint,sum_range_succ,mul_sub,sum_sub_distrib]
  ring

lemma lower (hh : 0<h) (U V : ℝ) (hu : 0≤U) (hv : 0≤V)
    (diag : U ≤ Z i (i+1))
    (row : ∀ x < i, U ≤ Z x i ∧ h*V ≤ RankHigh.delta Z x i)
    (bound : 1 ≤ 2*point h i*U^2+2*point h i^2*U*V) :
    h ≤ joint h Z (i+1)-joint h Z i := by
  rw [split_joint]
  have s : (point h i)^2*(2*U*(h*V)) ≤
      ∑ x ∈ range i, prob h x*((Z x (i+1))^2-(Z x i)^2) := by
    rw [← RankHigh.total,sum_mul]
    apply sum_le_sum
    intro x hx
    obtain ⟨c,d⟩ := row x (mem_range.mp hx)
    apply mul_le_mul_of_nonneg_left _ (prob_pos hh x).le
    unfold RankHigh.delta at d
    linarith only [mul_le_mul c d (mul_nonneg hh.le hv) (hu.trans c),
      sq_nonneg (Z x (i+1)-Z x i)]
  have p : 2*h*point h i ≤ prob h i := by
    rw [prob,point_step]
    linarith only [sq_nonneg h]
  linarith only [s,mul_le_mul p (pow_le_pow_left₀ hu diag 2) (sq_nonneg U) (prob_pos hh i).le,
    mul_le_mul_of_nonneg_left bound hh.le]

lemma upper (hh : 0<h) (U V : ℝ) (_hu : 0≤U) (hv : 0≤V)
    (post : ∀ x ≤ i, 0 ≤ Z x (i+1) ∧ Z x (i+1) ≤ U)
    (row : ∀ x < i, RankHigh.delta Z x i ≤ h*V)
    (bound : 2*point h (i+1)*U^2+2*point h i^2*U*V ≤ 1+10*max 0 (point h i-62/100)) :
    joint h Z (i+1)-joint h Z i ≤ h*(1+10*max 0 (point h i-62/100)) := by
  rw [split_joint]
  have s : (∑ x ∈ range i, prob h x*((Z x (i+1))^2-(Z x i)^2)) ≤
      (point h i)^2*(2*U*(h*V)) := by
    rw [← RankHigh.total,sum_mul]
    apply sum_le_sum
    intro x hx
    obtain ⟨a,b⟩ := post x (mem_range.mp hx).le
    have d := row x (mem_range.mp hx)
    apply mul_le_mul_of_nonneg_left _ (prob_pos hh x).le
    unfold RankHigh.delta at d
    linarith only [mul_le_mul_of_nonneg_left d a,
      mul_le_mul_of_nonneg_right b (mul_nonneg hh.le hv),sq_nonneg (Z x (i+1)-Z x i)]
  have p : prob h i ≤ 2*h*point h (i+1) := by
    rw [prob,point_step]
    linarith only [sq_nonneg h]
  obtain ⟨di,dj⟩ := post i le_rfl
  linarith only [s,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ di dj 2) (prob_pos hh i).le,
    mul_le_mul_of_nonneg_right p (sq_nonneg U),mul_le_mul_of_nonneg_left bound hh.le]

lemma rise (hh : 0<h) (t : ℝ) :
    10*h*max 0 (t-62/100) ≤ due (t+h)-due t := by
  unfold due
  rcases le_total (t-62/100) 0 with u|u
  · rw [max_eq_left u]
    linarith only [sq_nonneg (max 0 (t+h-62/100))]
  rw [max_eq_right u,max_eq_right (by linarith only [u,hh] : (0:ℝ) ≤ t+h-62/100)]
  linarith only [sq_nonneg h]

lemma early_price (hh : 0<h) (G : ℕ → ℝ) (zero : G 0=0)
    (upper : ∀ i < m, G (i+1)-G i ≤ h*(1+10*max 0 (point h i-62/100))) :
    G m-due (point h m) ≤ ∑ i ∈ range m, pay h G i := by
  let R := fun i => G i-due (point h i)
  have z : R 0 = 0 := by norm_num [R,zero,due,point]
  change R m ≤ _
  rw [← sub_zero (R m),← z,← sum_range_sub R]
  apply sum_le_sum
  intro i hi
  have a := rise hh (point h i)
  have b := mul_nonneg hh.le (le_max_left 0 (point h i-62/100))
  unfold R pay
  rw [point_step]
  exact le_min (by linarith only [a,upper i (mem_range.mp hi)]) (by linarith only [a,b])

lemma bound_cutoff (G : ℕ → ℝ) (z : G 0=0) (full : (n:ℝ)*h=1) (mn : m≤n) :
    ∑ i ∈ range n, pay h G i ≤ G m + (1-point h m) := by
  rw [← sum_range_add_sum_Ico _ mn]
  have a : ∑ i ∈ range m, pay h G i ≤ ∑ i ∈ range m, (G (i+1)-G i) :=
    sum_le_sum fun _ _ => min_le_right _ _
  have b : ∑ i ∈ Ico m n, pay h G i ≤ ∑ _i ∈ Ico m n, h :=
    sum_le_sum fun _ _ => min_le_left _ _
  rw [sum_range_sub G,z] at a
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub mn] at b
  unfold point
  linarith only [a,b,full]

lemma from_mid (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (atmid : ∀ x<cut n 630, 2871/5000 ≤ Z x (cut n 630)) :
    13086/100000 ≤ joint h Z (cut n 630) := by
  have p := (position n h hh full 630).1
  norm_num at p
  have q : 62999999/100000000 ≤ point h (cut n 630) := by linarith only [p,hs]
  calc
    _ ≤ point h (cut n 630)^2*(2871/5000)^2 := by
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤62999999/100000000) q 2]
    _ ≤ _ := by
      rw [← RankHigh.total,sum_mul]
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (atmid x (mem_range.mp hx)) 2) (prob_pos hh x).le

lemma final (hh : 0<h) (full : (n:ℝ)*h=1) (G : ℕ → ℝ) (zero : G 0=0)
    (atmid : 13086/100000 ≤ G (cut n 630))
    (early : ∀ i<cut n 630, G (i+1)-G i ≤ h*(1+10*max 0 (point h i-62/100)))
    (band : ∀ i, cut n 630 ≤ i → i<cut n 660 → h ≤ G (i+1)-G i)
    (top : 1-point h (cut n 660)-3/12500 ≤ ∑ i ∈ Ico (cut n 660) n, pay h G i) :
    5001/10000 ≤ ∑ i ∈ range n, pay h G i := by
  have a := early_price hh G zero early
  have p := (position n h hh full 630).2
  norm_num at p
  have q : due (point h (cut n 630)) ≤ 1/2000 := by
    have x : max 0 (point h (cut n 630)-62/100) ≤ 1/100 :=
      max_le (by norm_num) (by linarith only [p])
    unfold due
    linarith only [pow_le_pow_left₀ (le_max_left _ _) x 2]
  have c := cut_mono n (show 630 ≤ 660 by decide)
  have d := cut_mono n (show 660 ≤ 1000 by decide)
  rw [cut_full] at d
  have b : (∑ _i ∈ Ico (cut n 630) (cut n 660), h) ≤
      ∑ i ∈ Ico (cut n 630) (cut n 660), pay h G i := by
    exact sum_le_sum fun i hi => le_min le_rfl (band i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub c] at b
  rw [← sum_range_add_sum_Ico _ d,← sum_range_add_sum_Ico _ c]
  unfold point at a p q top
  linarith only [a,b,p,q,top,atmid]

end
end RankTriangle
set_option maxHeartbeats 2000000

theorem condorcet_rank_pair_triangle (n : ℕ) (h : ℝ) (hh : 0<h)
    (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000) (Z : RankHigh.Profile)
    (atmid : ∀ x<RankHigh.cut n 630, 2871/5000 ≤ Z x (RankHigh.cut n 630))
    (early : ∀ i<RankHigh.cut n 630, ∃ U V : ℝ, 0≤U ∧ 0≤V ∧
      (∀ x ≤ i, 0 ≤ Z x (i+1) ∧ Z x (i+1) ≤ U) ∧
      (∀ x < i, RankHigh.delta Z x i ≤ h*V) ∧
      2*RankHigh.point h (i+1)*U^2+2*RankHigh.point h i^2*U*V ≤
        1+10*max 0 (RankHigh.point h i-62/100))
    (band : ∀ i, RankHigh.cut n 630 ≤ i → i<RankHigh.cut n 660 →
      ∃ U V : ℝ, 0≤U ∧ 0≤V ∧ U ≤ Z i (i+1) ∧
      (∀ x < i, U ≤ Z x i ∧ h*V ≤ RankHigh.delta Z x i) ∧
      1 ≤ 2*RankHigh.point h i*U^2+2*RankHigh.point h i^2*U*V) :
    let G := fun i => ∑ x ∈ Finset.range i, RankHigh.prob h x*(Z x i)^2
    1-RankHigh.point h (RankHigh.cut n 660)-3/12500 ≤
      (∑ i ∈ Finset.Ico (RankHigh.cut n 660) n, min h (G (i+1)-G i)) →
    5001/10000 ≤ (∑ i ∈ Finset.range n, min h (G (i+1)-G i)) ∧
    ∀ i≤n, 5001/10000 ≤ G i + (1-RankHigh.point h i) := by
  intro G top
  have z : G 0=0 := by simp [G]
  have a := RankTriangle.final hh full G z (RankTriangle.from_mid hh full hs atmid)
    (by
      intro i hi
      obtain ⟨U,V,u,v,p,q,b⟩ := early i hi
      exact RankTriangle.upper hh U V u v p q b)
    (by
      intro i lo hi
      obtain ⟨U,V,u,v,p,q,b⟩ := band i lo hi
      exact RankTriangle.lower hh U V u v p q b) top
  exact ⟨a,fun i hi => a.trans (RankTriangle.bound_cutoff G z full hi)⟩
