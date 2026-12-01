import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PBInstance3
import AFTD.Kb.GameTheoryEconomics.PbInstance3IsAlphaCore

/-!
# pb_instance3_has_alpha_core

Topic: social_choice   Node: d39ccf89492a

Provenance: formalization of a published result. Source: scout/2611-36520-a-tight-bound-on-the-approximate-core-for-participatory-bud.md:201

A three-voter participatory budgeting instance I has a nonempty alpha-core if there exists a project allocation S that is in the alpha-core of I.
-/

/-- Predicate that a three-voter participatory budgeting instance has a nonempty alpha-core. -/
def pb_instance3_has_alpha_core (I : PBInstance3) (α : ℝ) : Prop := ∃ S : Finset (Fin I.numProjects), pb_instance3_is_alpha_core I α S
