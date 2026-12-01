import AFTD.Prelude

/-!
# PBInstance3

Topic: social_choice   Node: b3e5b23c748a

Provenance: formalization of a published result. Source: scout/2611-36520-a-tight-bound-on-the-approximate-core-for-participatory-bud.md:187

A participatory budgeting instance with three voters, a finite set of projects indexed by Fin numProjects with strictly positive real costs, a strictly positive real budget, and an approval set of approved projects for each of the three voters.
-/

/-- A participatory budgeting instance with three voters and approval ballots with cost utilities. -/
structure PBInstance3 where
  numProjects : ℕ
  cost : Fin numProjects → ℝ
  cost_pos : ∀ j, 0 < cost j
  budget : ℝ
  budget_pos : 0 < budget
  approves : Fin 3 → Finset (Fin numProjects)
