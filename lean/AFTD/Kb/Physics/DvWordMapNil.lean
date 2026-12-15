import AFTD.Prelude
import AFTD.Kb.Physics.DvWordMap

/-!
# dv_word_map_nil

Topic: quantum_mechanics   Node: 7138c72a6c03

Provenance: formalization of a published result. Source: arXiv:2612.01750, Section 4.6

The word map associated with the empty binary word is the identity function.
-/

/-- The empty word acts as the identity map. -/
lemma dv_word_map_nil (k : ℕ) (c : ℝ) :
    dv_word_map k [] c = c := by first | (simp_all; done) | omega | decide | linarith | positivity | (aesop; done)
