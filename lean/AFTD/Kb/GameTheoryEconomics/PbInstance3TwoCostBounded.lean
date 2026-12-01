import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PBInstance3

/-!
# pb_instance3_two_cost_bounded

Topic: social_choice   Node: 6edb116a3145

Provenance: original. Related work: arXiv:2611.36520

A three-voter participatory budgeting instance has two project costs with ratio at most r if there exist positive real numbers a ≤ b ≤ r * a such that every project has cost equal to a or b.
-/

/-- A three-voter participatory budgeting instance has two project costs with ratio bounded by r if all project costs are in {a, b} with 0 < a ≤ b ≤ r * a. -/
def pb_instance3_two_cost_bounded (I : PBInstance3) (r : ℝ) : Prop := ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b ≤ r * a ∧ ∀ j : Fin I.numProjects, I.cost j = a ∨ I.cost j = b
