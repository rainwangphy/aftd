import AFTD.Prelude

/-!
# plackett_luce_single_heavy_profile

Topic: social_choice   Node: aaaef5adecb6

Provenance: helper lemma. step towards plackett_luce_ranking_entropy_sharp_given_winner_entropy

The single-heavy reference weight vector on {0, ..., n-1}: coordinate 0 carries mass a and each of the other n-1 coordinates carries (1 - a)/(n - 1).
-/

/-- Reference profile: mass a on alternative 0, the remaining mass split evenly. -/
noncomputable def plackett_luce_single_heavy_profile (n : ℕ) (a : ℝ) : ℕ → ℝ := fun i => if i = 0 then a else (1 - a) / ((n : ℝ) - 1)
