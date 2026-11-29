import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Knapsack5Prob
import AFTD.Kb.GameTheoryEconomics.Knapsack5PrincipalVal
import AFTD.Kb.GameTheoryEconomics.MenuPrincipalPayoff

/-!
# knapsack5_expected_payoff

Topic: mechanism_design   Node: 2e0b886cc015

Provenance: formalization of a published result. Source: arXiv:2611.33095 Section 3

The expected principal payoff knapsack5_expected_payoff from an agent choice function choice : Bool × Bool × Bool → Option (Finset (Fin 5)) in the five-item knapsack instance, defined as the sum over ω : Bool × Bool × Bool of (knapsack5_prob ω : ℝ) * menu_principal_payoff (knapsack5_principal_val ω) (choice ω).
-/

open scoped BigOperators in
/-- Expected principal payoff under agent choices. -/
noncomputable def knapsack5_expected_payoff
    (choice : Bool × Bool × Bool → Option (Finset (Fin 5))) : ℝ := ∑ ω : Bool × Bool × Bool, (knapsack5_prob ω : ℝ) *
    menu_principal_payoff (knapsack5_principal_val ω) (choice ω)
