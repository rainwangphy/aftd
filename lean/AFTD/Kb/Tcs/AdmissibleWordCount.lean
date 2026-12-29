import AFTD.Prelude
import AFTD.Kb.Tcs.AdmissibleWords

/-!
# admissible_word_count

Topic: combinatorics   Node: cebb2c16012e

Provenance: formalization of a published result. Source: arXiv:2612.42426, Section 1

For any length r, alphabet parameter m, bound functions L and U from ℕ to ℕ, and sum s, the count of admissible words w : Fin r → ℕ in admissible_words r m L U whose sum ∑ t : Fin r, w t equals s: ((admissible_words r m L U).filter (fun w => ∑ t : Fin r, w t = s)).card.
-/

/-- The number of admissible words of length r on {0, ..., m} with bounds L and U whose entries sum to s. -/
def admissible_word_count (r m : ℕ) (L U : ℕ → ℕ) (s : ℕ) : ℕ := ((admissible_words r m L U).filter (fun w => ∑ t : Fin r, w t = s)).card
