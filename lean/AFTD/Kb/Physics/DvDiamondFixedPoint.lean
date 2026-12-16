import AFTD.Prelude
import AFTD.Kb.Physics.DvRepeaterMap

/-!
# dv_diamond_fixed_point

Topic: quantum_mechanics   Node: 0a444ccd09c3

Provenance: formalization of a published result. Source: OP-3628

For each natural number k, dv_diamond_fixed_point k is the real number chosen by Classical.epsilon to be an interior fixed point r ∈ Set.Ioo 0 1 of the diamond repeater map dv_repeater_map k false r = r.
-/

/-- Interior fixed point of the diamond repeater map F₀ in (0, 1). -/
noncomputable def dv_diamond_fixed_point (k : ℕ) : ℝ := Classical.epsilon (fun r => r ∈ Set.Ioo (0 : ℝ) 1 ∧ dv_repeater_map k false r = r)
