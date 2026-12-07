import AFTD.Prelude

/-!
# three_candidate_online_equalizer_identity

Topic: social_choice   Node: 3cb70917320e

Provenance: helper lemma. arXiv:2611.25709 Distortion in Online Voting, Lemma 9

The parameter t = sqrt(11) - 3 is a root of t^2 + 6t - 2 = 0, and evaluating the balanced-prefix two-completion equalizer (-t^2 + 2t + 4)/(t^2 + 2) at this root gives exactly (1+sqrt(11))/2.
-/

/-- Equalizer algebraic identity for the balanced-prefix two-completion family in online metric voting. -/
theorem three_candidate_online_equalizer_identity :
    let t : ℝ := Real.sqrt 11 - 3
    t ^ 2 + 6 * t - 2 = 0 ∧
    (-t ^ 2 + 2 * t + 4) / (t ^ 2 + 2) = (1 + Real.sqrt 11) / 2 := by
  intro t
  have hs : (Real.sqrt 11) ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  constructor
  · dsimp [t]
    linear_combination hs
  · have hden : t ^ 2 + 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hden (by norm_num : (2 : ℝ) ≠ 0)]
    dsimp [t]
    linear_combination (3 - Real.sqrt 11) * hs
