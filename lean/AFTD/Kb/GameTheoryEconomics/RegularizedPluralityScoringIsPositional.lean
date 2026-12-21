import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RegularizedPluralityScoreU
import AFTD.Kb.GameTheoryEconomics.RegularizedPluralityScoringVector
import AFTD.Kb.GameTheoryEconomics.IsPositionalScoringVector

/-!
# regularized_plurality_scoring_is_positional

Topic: social_choice   Node: 9cc585a613d8

Provenance: original. Related work: arXiv:2610.26535

For any natural number m ≥ 4 and rational number β with 0 ≤ β < 1, the scoring vector regularized_plurality_scoring_vector m β is a positional scoring vector.
-/

lemma regularized_plurality_scoring_is_positional_u_nonneg (m : ℕ) (hm : 4 ≤ m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    0 ≤ regularized_plurality_score_u m β := by
  unfold regularized_plurality_score_u
  have h1 : 0 ≤ 1 - β := by linarith
  have hm1 : 0 ≤ (m : ℚ) - 1 := by
    have : (4 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have h2 : 0 < 1 + ((m : ℚ) - 1) * β := by
    have : 0 ≤ ((m : ℚ) - 1) * β := mul_nonneg hm1 hβ0
    linarith
  exact div_nonneg h1 (le_of_lt h2)

lemma regularized_plurality_scoring_is_positional_u_le_one (m : ℕ) (hm : 4 ≤ m)
    (β : ℚ) (hβ0 : 0 ≤ β) :
    regularized_plurality_score_u m β ≤ 1 := by
  unfold regularized_plurality_score_u
  have hm1 : 0 ≤ (m : ℚ) - 1 := by
    have : (4 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have hden : 0 < 1 + ((m : ℚ) - 1) * β := by
    have : 0 ≤ ((m : ℚ) - 1) * β := mul_nonneg hm1 hβ0
    linarith
  rw [div_le_iff₀ hden]
  have : 1 - β ≤ 1 * (1 + ((m : ℚ) - 1) * β) := by
    ring_nf
    have : 0 ≤ (m : ℚ) * β := mul_nonneg (by exact_mod_cast (by omega : 0 ≤ m)) hβ0
    linarith
  exact this

/-- The regularized plurality scoring vector is a valid positional scoring vector. -/
theorem regularized_plurality_scoring_is_positional (m : ℕ) (hm : 4 ≤ m)
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    is_positional_scoring_vector m (regularized_plurality_scoring_vector m β) := by
  unfold is_positional_scoring_vector
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    unfold regularized_plurality_scoring_vector
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ↓reduceIte]
      by_cases hj : (j : ℕ) = 0
      · simp [hj]
      · simp [hj]
        exact regularized_plurality_scoring_is_positional_u_le_one m hm β hβ0
    · simp only [hi, ↓reduceIte]
      have hj : ¬ (j : ℕ) = 0 := by
        intro hj0
        have : (i : ℕ) ≤ (j : ℕ) := hij
        omega
      simp only [hj, ↓reduceIte]
      exact le_rfl
  · intro i
    unfold regularized_plurality_scoring_vector
    by_cases hi : (i : ℕ) = 0
    · simp [hi]
    · simp [hi]
      exact regularized_plurality_scoring_is_positional_u_nonneg m hm β hβ0 hβ1
  · have hm0 : 0 < m := by omega
    use hm0
    unfold regularized_plurality_scoring_vector
    simp
