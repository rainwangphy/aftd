import AFTD.Prelude

/-!
# condorcet_oblivious_split_cuts

Topic: social_choice   Node: 741c2c1af1a7

Provenance: helper lemma. OP-4157, IN-2930. Step for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. Tests a proposed coupling or association principle for condorcet_oblivious_sampling_ceiling.

For t,z nonnegative reals with 4t³=1 and z⁴=1−3t/4+.84⁴−.81⁴, an integer s in {1,2,3} and a real u ≥ 3t/4, the following expression is at least u−3t/4+.0001. When u ≤ .81 use u^(3−s)(u−3t/4)+u³(1−z^(4−s)+.84^(4−s)−.81^(4−s)). Otherwise use u³+u−1. These are the middle cut and large-rank lower estimate for the split rotation in the rank relaxation.
-/

open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem condorcet_oblivious_split_cuts (t z : ℝ)
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hc : 4*t^3=1)
    (he : z^4 = 1 - 3*t/4 + (84/100:ℝ)^4 - (81/100:ℝ)^4)
    (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ 3)
    (u : ℝ) (hu : 3*t/4 ≤ u) :
    u - 3*t/4 + 1/10000 ≤
      if u ≤ 81/100 then u^(3-s)*(u-3*t/4) +
        u^3*(1 - z^(4-s) + (84/100:ℝ)^(4-s) - (81/100:ℝ)^(4-s))
      else u^3 + u - 1 := by
  have ht' : 47247/100000 ≤ 3*t/4 := by
    by_contra! hh
    have h : t < 4*(47247/100000:ℝ)/3 := by linarith
    have h' := pow_le_pow_left₀ ht h.le 3
    linarith only [hc,h']
  have hz' : z ≤ 8783/10000 := by
    by_contra! hh
    have h' := pow_le_pow_left₀ (by positivity) hh.le 4
    linarith only [he,h',ht']
  have hu' : 47/100 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  split_ifs with hu1
  · have he1 := mul_nonneg (show 0 ≤ 3*t/4 - 47247/100000 by linarith)
      (show 0 ≤ 1-u^2 by nlinarith)
    have he2 := mul_nonneg (show 0 ≤ 3*t/4 - 47247/100000 by linarith)
      (show 0 ≤ 1-u by linarith)
    have h3 : 0 ≤ u^3 := by positivity
    interval_cases s
    · have hb : (383/1000:ℝ) ≤ 1-z^3+(84/100:ℝ)^3-(81/100:ℝ)^3 :=
        by linarith only [pow_le_pow_left₀ hz hz' 3]
      have H := mul_nonneg (sq_nonneg (u-618/1000))
        (show 0 ≤ (1383/1000)*(u+2*(618/1000))-47247/100000 by linarith)
      norm_num
      linarith only [he1, mul_le_mul_of_nonneg_left hb h3, H, hu',hu1]
    · have hb : (277/1000:ℝ) ≤ 1-z^2+(84/100:ℝ)^2-(81/100:ℝ)^2 :=
        by linarith only [pow_le_pow_left₀ hz hz' 2]
      have H := mul_nonneg (sq_nonneg (u-59/100))
        (show 0 ≤ (277/1000)*(u+2*(59/100))+1 by linarith)
      norm_num
      linarith only [he2, mul_le_mul_of_nonneg_left hb h3, H, hu',hu1]
    · have hb : 15/100 ≤ 1-z+84/100-81/100 := by linarith
      have hu3 := pow_le_pow_left₀ (by positivity) hu' 3
      norm_num
      linarith only [mul_le_mul_of_nonneg_left hb h3,hu3]
  · have hu3 := pow_le_pow_left₀ (by positivity) (le_of_not_ge hu1) 3
    linarith only [hu3,ht']
