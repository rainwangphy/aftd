import AFTD.Prelude
import AFTD.Kb.Physics.DvRepeaterMap

/-!
# dv_word_map

Topic: quantum_mechanics   Node: a6546f0f13ba

Provenance: formalization of a published result. Source: arXiv:2612.01750, Section 4.6

For a word w of boolean letters and repeater width k, G_w(c) is the composition of the repeater maps F_{w[i]} applied in reading order starting from concurrence c.
-/

/-- Evaluation of the composite repeater map along a binary word in reading order. -/
noncomputable def dv_word_map (k : ℕ) (w : List Bool) (c : ℝ) : ℝ :=
  w.foldl (fun x b => dv_repeater_map k b x) c
