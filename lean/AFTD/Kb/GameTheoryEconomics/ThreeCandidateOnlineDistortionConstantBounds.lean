import AFTD.Prelude

/-!
# three_candidate_online_distortion_constant_bounds

Topic: social_choice   Node: ca60581ca48c

Provenance: helper lemma. arXiv:2611.25709 Distortion in Online Voting

The three-candidate online randomized distortion constant (1+sqrt(11))/2 strictly exceeds the general randomized lower bound 2, is strictly less than the optimal three-candidate deterministic distortion sqrt(13), which in turn is strictly less than the general deterministic upper bound 2+sqrt(5).
-/

/-- Separation of distortion constants between randomized and deterministic online metric voting. -/
theorem three_candidate_online_distortion_constant_bounds :
    2 < (1 + Real.sqrt 11) / 2 ∧
    (1 + Real.sqrt 11) / 2 < Real.sqrt 13 ∧
    Real.sqrt 13 < 2 + Real.sqrt 5 := by
  have h11_gt : 3 < Real.sqrt 11 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have h11_lt : Real.sqrt 11 < 4 := by
    rw [Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 11) (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have h13_gt : (5 : ℝ) / 2 < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 2)]
    norm_num
  have h13_lt : Real.sqrt 13 < 4 := by
    rw [Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have h5_gt : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith
