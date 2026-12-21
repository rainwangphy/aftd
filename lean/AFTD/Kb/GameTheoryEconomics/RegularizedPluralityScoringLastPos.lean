import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RegularizedPluralityScoreU
import AFTD.Kb.GameTheoryEconomics.RegularizedPluralityScoringVector
import AFTD.Kb.GameTheoryEconomics.ScoringLast

/-!
# regularized_plurality_scoring_last_pos

Topic: social_choice   Node: bd214c01bd1f

Provenance: original. Related work: arXiv:2610.26535

For any natural number m ≥ 4 and rational number β with 0 ≤ β < 1, the last-place score of regularized_plurality_scoring_vector m β is strictly positive.
-/

/-- The last-place score of the regularized plurality vector is strictly positive. -/
theorem regularized_plurality_scoring_last_pos (m : ℕ) (hm : 4 ≤ m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    0 < scoring_last m (by omega) (regularized_plurality_scoring_vector m β) := by
  dsimp [scoring_last, regularized_plurality_scoring_vector, regularized_plurality_score_u]
  split_ifs with h
  · exfalso
    omega
  · apply div_pos
    · linarith
    · have hmQ : (4 : ℚ) ≤ m := by exact_mod_cast hm
      have : (0 : ℚ) ≤ (m : ℚ) - 1 := by linarith
      nlinarith
