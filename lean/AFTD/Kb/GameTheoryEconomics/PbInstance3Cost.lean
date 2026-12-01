import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PBInstance3

/-!
# pb_instance3_cost

Topic: social_choice   Node: e05816f1839e

Provenance: formalization of a published result. Source: scout/2611-36520-a-tight-bound-on-the-approximate-core-for-participatory-bud.md:190

The total cost of a subset S of projects in a three-voter participatory budgeting instance I, defined as the sum of costs of all projects in S.
-/

/-- The total cost of a subset of projects in a three-voter participatory budgeting instance. -/
def pb_instance3_cost (I : PBInstance3) (S : Finset (Fin I.numProjects)) : ℝ := ∑ j ∈ S, I.cost j
