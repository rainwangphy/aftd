import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PBInstance3

/-!
# pb_instance3_satisfaction

Topic: social_choice   Node: aa11dbd533d4

Provenance: formalization of a published result. Source: scout/2611-36520-a-tight-bound-on-the-approximate-core-for-participatory-bud.md:196

The satisfaction of voter i from a project allocation S in a three-voter participatory budgeting instance I, defined as the total cost of projects in S approved by voter i.
-/

/-- The satisfaction of a voter from a project allocation in a three-voter participatory budgeting instance. -/
def pb_instance3_satisfaction (I : PBInstance3) (i : Fin 3) (S : Finset (Fin I.numProjects)) : ℝ := ∑ j ∈ S ∩ I.approves i, I.cost j
