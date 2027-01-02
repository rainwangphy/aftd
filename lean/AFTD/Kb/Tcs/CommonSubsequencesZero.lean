import AFTD.Prelude
import AFTD.Kb.Tcs.CommonSubsequences
import AFTD.Kb.Tcs.NotIsStringAttractorEmpty

/-!
# common_subsequences_zero

Topic: information   Node: 4dcd6f09183f

Provenance: helper lemma. arXiv:2612.50645, Lemma 1 proof

For any lists u and v over an alphabet with decidable equality, the finite set common_subsequences 0 u v is the singleton containing only the empty list.
-/

/-- The set of common subsequences of length 0 consists solely of the empty list. -/
theorem common_subsequences_zero {α : Type*} [DecidableEq α] (u v : List α) : common_subsequences 0 u v = {[]} := by first | exact not_is_string_attractor_empty | (apply not_is_string_attractor_empty <;> assumption) | (apply not_is_string_attractor_empty <;> simp_all) | simpa using not_is_string_attractor_empty | (simp only [common_subsequences] at *; first | exact not_is_string_attractor_empty | (apply not_is_string_attractor_empty <;> assumption) | (apply not_is_string_attractor_empty <;> simp_all) | simpa using not_is_string_attractor_empty)
