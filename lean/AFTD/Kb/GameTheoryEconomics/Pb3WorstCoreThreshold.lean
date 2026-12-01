import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PBInstance3
import AFTD.Kb.GameTheoryEconomics.PbInstance3CoreThreshold

/-!
# pb3_worst_core_threshold

Topic: social_choice   Node: 126a771fcb83

Provenance: original. Related work: OP-2583

The worst-case core threshold F(M) over all three-voter participatory budgeting instances with at most M projects, defined as the supremum over all such instances I of the infimum alpha >= 1 for which I has a nonempty alpha-core.
-/

/-- The supremum over three-voter participatory budgeting instances with at most M projects of their core threshold. -/
noncomputable def pb3_worst_core_threshold (M : ℕ) : ℝ := sSup {x : ℝ | ∃ (I : PBInstance3), I.numProjects ≤ M ∧ x = pb_instance3_core_threshold I}
