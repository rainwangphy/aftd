import AFTD.Prelude

/-!
# is_three_valued

Topic: fair_division   Node: 3a88360ea5d2

Provenance: formalization of a published result. Source: arXiv:2612.47109 Sec. 8

An agent-item valuation profile v : Agent → Item → ℝ is three-valued if there exist nonnegative real numbers a, b, and d such that for every agent i and item g, v i g = a ∨ v i g = b ∨ v i g = d.
-/

/-- An agent-item valuation profile is three-valued if all values lie in {a, b, d} for non-negative reals a, b, d. -/
def is_three_valued {Agent Item : Type*} (v : Agent → Item → ℝ) : Prop :=
  ∃ a b d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ ∀ (i : Agent) (g : Item), v i g = a ∨ v i g = b ∨ v i g = d
