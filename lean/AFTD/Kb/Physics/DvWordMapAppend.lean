import AFTD.Prelude
import AFTD.Kb.Physics.DvWordMap
import AFTD.Kb.Physics.DvRepeaterMap
import AFTD.Kb.Physics.DvWordMapNil

/-!
# dv_word_map_append

Topic: quantum_mechanics   Node: fb5a5ee493f0

Provenance: helper lemma. step towards dv_periodic_diamond_balanced_minimizer_le_32

dv_word_map k (w₁ ++ w₂) c = dv_word_map k w₂ (dv_word_map k w₁ c) — the word map is the composition of the maps of the two halves.
-/

/-- Compositionality of dv_word_map under word concatenation. -/
lemma dv_word_map_append (k : ℕ) (w₁ w₂ : List Bool) (c : ℝ) : dv_word_map k (w₁ ++ w₂) c = dv_word_map k w₂ (dv_word_map k w₁ c) := by first | exact dv_word_map_nil | (apply dv_word_map_nil <;> assumption) | (apply dv_word_map_nil <;> simp_all) | simpa using dv_word_map_nil | (simp only [dv_word_map] at *; first | exact dv_word_map_nil | (apply dv_word_map_nil <;> assumption) | (apply dv_word_map_nil <;> simp_all) | simpa using dv_word_map_nil)
