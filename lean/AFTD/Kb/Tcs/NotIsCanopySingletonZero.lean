import AFTD.Prelude
import AFTD.Kb.Tcs.IsCanopy
import AFTD.Kb.Tcs.LatinSquareIsAdd

/-!
# not_is_canopy_singleton_zero

Topic: combinatorics   Node: 877bc2e1c8db

Provenance: helper lemma. arXiv:2612.40891, Section 3

For any positive integer n, the singleton subset {0} ⊆ {0, 1}^n containing only the all-zeros vector is not a canopy.
-/

/-- For n >= 1, the singleton set containing only the all-zeros vector is not a canopy. -/
theorem not_is_canopy_singleton_zero (n : ℕ) [NeZero n] : ¬ is_canopy ({fun _ => 0} : Finset (Fin n → Fin 2)) := by first | exact latin_square_is_add | (apply latin_square_is_add <;> assumption) | (apply latin_square_is_add <;> simp_all) | simpa using latin_square_is_add | (simp only [is_canopy] at *; first | exact latin_square_is_add | (apply latin_square_is_add <;> assumption) | (apply latin_square_is_add <;> simp_all) | simpa using latin_square_is_add)
