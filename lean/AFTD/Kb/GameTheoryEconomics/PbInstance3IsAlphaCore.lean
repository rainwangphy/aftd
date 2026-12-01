import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PBInstance3
import AFTD.Kb.GameTheoryEconomics.PbInstance3Cost
import AFTD.Kb.GameTheoryEconomics.PbInstance3Satisfaction

/-!
# pb_instance3_is_alpha_core

Topic: social_choice   Node: 4c64ae5b506c

Provenance: formalization of a published result. Source: scout/2611-36520-a-tight-bound-on-the-approximate-core-for-participatory-bud.md:201

A project allocation S is in the alpha-core of a three-voter participatory budgeting instance I if S is feasible (its total cost is at most the budget) and for every nonempty coalition Q of voters and every alternative project allocation T with total cost at most |Q| * budget / (3 * alpha), there exists a voter i in Q whose satisfaction from T is at most their satisfaction from S.
-/

/-- Predicate that a project allocation is feasible and in the alpha-core of a three-voter participatory budgeting instance. -/
def pb_instance3_is_alpha_core (I : PBInstance3) (α : ℝ) (S : Finset (Fin I.numProjects)) : Prop := pb_instance3_cost I S ≤ I.budget ∧
    ∀ (Q : Finset (Fin 3)), Q.Nonempty →
      ∀ (T : Finset (Fin I.numProjects)),
        pb_instance3_cost I T ≤ (Q.card : ℝ) * I.budget / (3 * α) →
          ∃ i ∈ Q, pb_instance3_satisfaction I i T ≤ pb_instance3_satisfaction I i S
