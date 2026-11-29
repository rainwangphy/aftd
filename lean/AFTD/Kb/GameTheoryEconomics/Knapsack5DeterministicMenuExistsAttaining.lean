import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Knapsack5Feasible
import AFTD.Kb.GameTheoryEconomics.Knapsack5AgentVal
import AFTD.Kb.GameTheoryEconomics.Knapsack5PrincipalVal
import AFTD.Kb.GameTheoryEconomics.Knapsack5ExpectedPayoff
import AFTD.Kb.GameTheoryEconomics.DeterministicMenu
import AFTD.Kb.GameTheoryEconomics.AcceptedReports
import AFTD.Kb.GameTheoryEconomics.IsMenuBestResponse
import AFTD.Kb.GameTheoryEconomics.Knapsack5Prob
import AFTD.Kb.GameTheoryEconomics.MenuPrincipalPayoff

/-!
# knapsack5_deterministic_menu_exists_attaining

Topic: mechanism_design   Node: 3c85b0da7a8b

Provenance: formalization of a published result. Source: arXiv:2611.33095 Proposition 3.1

There exists a deterministic menu M : deterministic_menu (Fin 5) such that for all η : ℝ with 0 < η and η < 1, there exists an agent best response choice for which knapsack5_expected_payoff choice = 10.
-/

/-- Payoff 10 is attainable by a deterministic menu. -/
theorem knapsack5_deterministic_menu_exists_attaining :
    ∃ (M : deterministic_menu (Fin 5)), ∀ (η : ℝ), 0 < η → η < 1 →
      ∃ (choice : Bool × Bool × Bool → Option (Finset (Fin 5))),
        (∀ ω : Bool × Bool × Bool,
          is_menu_best_response
            (accepted_reports {S | knapsack5_feasible S} M (knapsack5_principal_val ω))
            (knapsack5_agent_val η)
            (choice ω)) ∧
        knapsack5_expected_payoff choice = 10 := by
  let M : deterministic_menu (Fin 5) := {p | p.1 = ({3} : Finset (Fin 5))}
  have hval3 : ∀ ω : Bool × Bool × Bool, knapsack5_principal_val ω (3 : Fin 5) = 10 := by
    rintro ⟨a, b, j⟩
    cases a <;> cases b <;> cases j <;> simp [knapsack5_principal_val]
  refine ⟨M, ?_⟩
  intro η hη0 hη1
  refine ⟨fun _ => some {3}, ?_, ?_⟩
  · intro ω
    unfold is_menu_best_response
    change ({3} : Finset (Fin 5)) ∈ accepted_reports {S | knapsack5_feasible S} M (knapsack5_principal_val ω) ∧
      (∀ S ∈ accepted_reports {S | knapsack5_feasible S} M (knapsack5_principal_val ω),
        (∑ i ∈ S, knapsack5_agent_val η i) ≤ ∑ i ∈ ({3}:Finset (Fin 5)), knapsack5_agent_val η i) ∧
      (0 ≤ ∑ i ∈ ({3}:Finset (Fin 5)), knapsack5_agent_val η i)
    refine ⟨?_, ?_, ?_⟩
    · unfold accepted_reports
      simp [M, knapsack5_feasible, knapsack5_weight]
    · intro S hS
      unfold accepted_reports at hS
      simp only [Set.mem_setOf_eq] at hS
      have hSeq : S = {3} := by simpa [M] using hS.2.2
      rw [hSeq]
    · rw [Finset.sum_singleton]
      norm_num [knapsack5_agent_val]
  · unfold knapsack5_expected_payoff
    simp only [menu_principal_payoff]
    have hpay : ∀ ω : Bool × Bool × Bool,
        (∑ i ∈ ({3} : Finset (Fin 5)), knapsack5_principal_val ω i) = 10 := by
      intro ω
      rw [Finset.sum_singleton]
      exact hval3 ω
    have huniv : (Finset.univ : Finset (Bool × Bool × Bool)) =
        {(true,(true,true)),(true,(true,false)),(true,(false,true)),(true,(false,false)),
         (false,(true,true)),(false,(true,false)),(false,(false,true)),(false,(false,false))} := by
      decide
    rw [huniv]
    simp [hpay, knapsack5_prob]
    norm_num
