import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoTypeAsymmetryGood
import AFTD.Kb.GameTheoryEconomics.TwoTypeWeight
import AFTD.Kb.GameTheoryEconomics.TwoTypeDeficit

/-!
# two_type_valuation

Topic: fair_division   Node: ba4698b1b653

Provenance: formalization of a published result. Source: arXiv:2612.06238, Definition 2.1

The real-valued additive valuation function for agent type τ : Fin 2 on goods g : TwoTypeAsymmetryGood l, defined by two_type_valuation l τ g = 4 * two_type_weight l g - two_type_deficit l τ g.
-/

/-- Additive valuation v_tau = 4 * w - d_tau for agent type tau in {0, 1}. -/
def two_type_valuation (l : ℕ) (τ : Fin 2) (g : TwoTypeAsymmetryGood l) : ℝ := 4 * two_type_weight l g - two_type_deficit l τ g
