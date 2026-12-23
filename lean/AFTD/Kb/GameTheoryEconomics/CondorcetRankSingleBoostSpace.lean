import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankSingleBoostHigh
import AFTD.Kb.GameTheoryEconomics.CondorcetRankHighSaturationObstruction
import AFTD.Kb.GameTheoryEconomics.CondorcetRankRedrawGrid
import AFTD.Kb.GameTheoryEconomics.CondorcetRankRedrawExcess
import AFTD.Kb.GameTheoryEconomics.CondorcetRankFixedRedrawObstruction
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# condorcet_rank_single_boost_space

Topic: social_choice   Node: 3596ce0081db

Provenance: helper lemma. OP-4157, IN-2651. Four-seat opposition in https://hexagonmath.org/pdf/2611.00898v1. The rank calculations continue state/campaigns/condorcet_four_tools/redraw_gain.md.

For the same shared pair and private pair, take three saturated transitions with redraws .08, .115, .08 and replicate four times independently given the shared maximum after each redraw. On n equal bins with n at least 100 million the sum of positive bin deficits below 1/n in the four successive input distributions is at least .467, .441, .448, .437 respectively.
-/

open Finset RankHigh RankCooling RankCold RankBoost
namespace RankBoostMass
set_option maxHeartbeats 6200000
set_option maxRecDepth 12000

def counts (R : Grid) (j : ℕ) : RankHigh.Box := ⟨minD R j/K^2,0,0,0⟩
def sumD (R : Grid) := RankHigh.tail (fun j => (counts R j).l) 660 * 99999
noncomputable section
variable {n : ℕ} {h : ℝ} {F Y : RankHigh.Profile} {R : Grid}

def space (n : ℕ) (h : ℝ) (F : RankHigh.Profile) :=
  ∑ i ∈ range n, max 0 (h-RankHigh.mass n h F i)

lemma count_row (R : Grid) (j : ℕ) :
    r (counts R j).l ≤ RankHigh.wt (r (left j)) (r (R j).box.l) (r (R j).box.g)+r (R j).fee := by
  have a := nat_low (minD R j) (K^2)
  unfold counts
  dsimp only
  unfold r RankHigh.wt
  unfold minD widthE RankHigh.width K at a ⊢
  push_cast at a
  linarith only [a]

lemma capacity (hh : 0<h) (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (before : highBox n h F R)
    (fin : ∀ x<n, F x n=1) (pos : ∀ x<n, 0≤ F x 0) (b : ℕ)
    (test : (b+341)*K^2 ≤ 1000*sumD R) :
    (b:ℝ)/1000 ≤ space n h F := by
  have c := cut_mono n (show 660 ≤ 1000 by decide)
  rw [cut_full] at c
  have a := under_sum hh full hs (counts R) 660 (by decide) (mass n h F) (by
    intro k lo hi i p
    have e := (count_row R k).trans (density_low hh full hs before lo hi p)
    exact (le_div_iff₀ hh).mp e)
  have u : ((b:ℝ)+341)/1000 ≤ lowSum (counts R) 660 := by
    have q := (Nat.cast_le (α:=ℝ)).mpr test
    unfold sumD K at q
    unfold lowSum r
    push_cast at q ⊢
    linarith only [q]
  have d : ∑ i ∈ range n, mass n h F i ≤ 1 := by
    unfold RankHigh.mass
    rw [sum_comm]
    calc
      _ ≤ ∑ x ∈ range n, prob h x := by
        apply sum_le_sum
        intro x hx
        unfold RankHigh.delta
        rw [← mul_sum,sum_range_sub (F x),fin x (mem_range.mp hx)]
        linarith only [mul_nonneg (prob_pos hh x).le (pos x (mem_range.mp hx))]
      _ = 1 := by rw [RankHigh.total,point,full,one_pow]
  rw [← sum_range_add_sum_Ico _ c] at d
  have p := (position n h hh full 660).1
  have e : (∑ i ∈ range (cut n 660), (h-mass n h F i)) ≤ space n h F := by
    unfold space
    refine le_trans (sum_le_sum fun i hi => le_max_right 0 (h-mass n h F i)) ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono c) (fun _ _ _ => le_max_left _ _)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at e
  unfold point at p
  norm_num at p
  linarith only [u,a,d,p,e,hs]

lemma t1 : (467+341)*K^2 ≤ 1000*sumD startRow := by decide +kernel
lemma t2 : (441+341)*K^2 ≤ 1000*sumD r2 := by decide +kernel
lemma t3 : (448+341)*K^2 ≤ 1000*sumD r3 := by decide +kernel
lemma t4 : (437+341)*K^2 ≤ 1000*sumD r4 := by decide +kernel
end
end RankBoostMass
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem condorcet_rank_single_boost_space (n : ℕ) (h : ℝ) (hh : 0<h)
    (full : (n:ℝ)*h=1) (hs : h ≤ 1/100000000)
    (A B C : RankHigh.Profile)
    (a : RankHigh.Saturates n h (RankHigh.start h) A)
    (b : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h (2/25) A)) B)
    (c : RankHigh.Saturates n h (RankHigh.power (RankCooling.mix h (23/200) B)) C) :
    let S := fun F => ∑ i ∈ Finset.range n, max 0 (h-RankHigh.mass n h F i)
    467/1000 ≤ S (RankHigh.start h) ∧
    441/1000 ≤ S (RankHigh.power (RankCooling.mix h (2/25) A)) ∧
    448/1000 ≤ S (RankHigh.power (RankCooling.mix h (23/200) B)) ∧
    437/1000 ≤ S (RankHigh.power (RankCooling.mix h (2/25) C)) := by
  obtain ⟨a2,t2⟩ := RankBoost.boost hh full hs RankBoost.rateA a
    (RankCold.base hh full hs) (RankBoost.initLow hh full hs) RankBoost.ok1
  obtain ⟨a3,t3⟩ := RankBoost.boost hh full hs RankBoost.rateB b a2 t2 RankBoost.ok2
  obtain ⟨a4,_⟩ := RankBoost.boost hh full hs RankBoost.rateA c a3 t3 RankBoost.ok3
  have powerfull {F Y : RankHigh.Profile} (sat : RankHigh.Saturates n h F Y)
      (ρ : ℝ) (x : ℕ) (xn : x<n) :
      RankHigh.power (RankCooling.mix h ρ Y) x n = 1 := by
    rw [RankHigh.power,RankCooling.full_mix sat full x xn,one_pow]
  have q1 := RankBoostMass.capacity hh full hs (RankCold.base hh full hs)
    (fun x hx => by simp [RankHigh.start,hx,RankHigh.point,full])
    (fun x hx => by simp [RankHigh.start]) 467 RankBoostMass.t1
  have q2 := RankBoostMass.capacity hh full hs a2 (powerfull a (2/25))
    (fun x hx => by unfold RankHigh.power; positivity) 441 RankBoostMass.t2
  have q3 := RankBoostMass.capacity hh full hs a3 (powerfull b (23/200))
    (fun x hx => by unfold RankHigh.power; positivity) 448 RankBoostMass.t3
  have q4 := RankBoostMass.capacity hh full hs a4 (powerfull c (2/25))
    (fun x hx => by unfold RankHigh.power; positivity) 437 RankBoostMass.t4
  simp only [Nat.cast_ofNat] at q1 q2 q3 q4
  exact ⟨q1,q2,q3,q4⟩
