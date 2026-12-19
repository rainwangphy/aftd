import AFTD.Prelude
import AFTD.Kb.Physics.DvWordMap
import AFTD.Kb.Physics.DvRepeaterMap
import AFTD.Kb.Physics.DvWordMapNil
import AFTD.Kb.Physics.DvRepeaterParallel
import AFTD.Kb.Physics.DvWordMapAppend

/-!
# dv_word_map_singleton

Topic: quantum_mechanics   Node: 4c58e118ff6d

Provenance: helper lemma. step towards dv_periodic_diamond_balanced_minimizer_le_32

The word map of a one-letter word is the corresponding repeater letter map: dv_word_map k [b] c = dv_repeater_map k b c.
-/

/-- A singleton word map is the letter map. -/
lemma dv_word_map_singleton (k : ℕ) (b : Bool) (c : ℝ) : dv_word_map k [b] c = dv_repeater_map k b c := by first | exact dv_word_map_append | (apply dv_word_map_append <;> assumption) | (apply dv_word_map_append <;> simp_all) | simpa using dv_word_map_append | (simp only [dv_repeater_map, dv_word_map] at *; first | exact dv_word_map_append | (apply dv_word_map_append <;> assumption) | (apply dv_word_map_append <;> simp_all) | simpa using dv_word_map_append)
