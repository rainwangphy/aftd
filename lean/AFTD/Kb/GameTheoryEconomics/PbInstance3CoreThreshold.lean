import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PBInstance3
import AFTD.Kb.GameTheoryEconomics.PbInstance3HasAlphaCore

/-!
# pb_instance3_core_threshold

Topic: social_choice   Node: ea4b5bda3603

Provenance: formalization of a published result. Source: scout/2611-36520-a-tight-bound-on-the-approximate-core-for-participatory-bud.md:148

The core threshold of a three-voter participatory budgeting instance I, defined as the infimum of all alpha >= 1 such that I has a nonempty alpha-core.
-/

/-- The infimum alpha >= 1 for which the alpha-core of a three-voter participatory budgeting instance is nonempty. -/
noncomputable def pb_instance3_core_threshold (I : PBInstance3) : ℝ := sInf {α : ℝ | 1 ≤ α ∧ pb_instance3_has_alpha_core I α}
