import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Knapsack5Prob
import AFTD.Kb.GameTheoryEconomics.Knapsack5Feasible
import AFTD.Kb.GameTheoryEconomics.Knapsack5PrincipalVal

/-!
# knapsack5_expected_offline_opt

Topic: mechanism_design   Node: 8d5f6ebac362

Provenance: formalization of a published result. Source: arXiv:2611.33095 Section 3

The expected offline optimum knapsack5_expected_offline_opt : ℝ in the five-item knapsack instance, defined as the sum over ω : Bool × Bool × Bool of (knapsack5_prob ω : ℝ) times sSup {r : ℝ | ∃ S : Finset (Fin 5), knapsack5_feasible S ∧ r = ∑ i ∈ S, knapsack5_principal_val ω i}.
-/

open scoped BigOperators in
/-- Expected offline optimum for the five-item knapsack instance. -/
noncomputable def knapsack5_expected_offline_opt : ℝ := ∑ ω : Bool × Bool × Bool, (knapsack5_prob ω : ℝ) *
    sSup {r : ℝ | ∃ S : Finset (Fin 5), knapsack5_feasible S ∧ r = ∑ i ∈ S, knapsack5_principal_val ω i}
