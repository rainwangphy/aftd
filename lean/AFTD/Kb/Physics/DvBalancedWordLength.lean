import AFTD.Prelude
import AFTD.Kb.Physics.DvBalancedWord
import AFTD.Kb.Tcs.TeamTLength

/-!
# dv_balanced_word_length

Topic: quantum_mechanics   Node: 552cb669d8c4

Provenance: formalization of a published result. Source: folklore

The balanced binary word dv_balanced_word n m has length n.
-/

/-- The length of the balanced binary word of parameter n is n. -/
lemma dv_balanced_word_length (n m : ℕ) :
    (dv_balanced_word n m).length = n := by first | exact team_T_length | (apply team_T_length <;> assumption) | (apply team_T_length <;> simp_all) | simpa using team_T_length | (simp only [dv_balanced_word] at *; first | exact team_T_length | (apply team_T_length <;> assumption) | (apply team_T_length <;> simp_all) | simpa using team_T_length)
