import AFTD.Prelude

/-!
# is_single_value_perturbation

Topic: fair_division   Node: b2585edcc113

Provenance: formalization of a published result. Source: arXiv:2612.18859 Sec. 2

A valuation profile v' : Agent → Item → ℝ is a single-value perturbation of v : Agent → Item → ℝ if there exist an agent i : Agent and an item g : Item such that for every agent-item pair (i', g') ≠ (i, g), v' i' g' = v i' g'.
-/

/-- A valuation profile v' is a single-value perturbation of v if they differ at at most one agent-good pair. -/
def is_single_value_perturbation {Agent Item : Type*} (v v' : Agent → Item → ℝ) : Prop := ∃ (i : Agent) (g : Item), ∀ (i' : Agent) (g' : Item), (i', g') ≠ (i, g) → v' i' g' = v i' g'
