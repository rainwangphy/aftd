import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubmodularMmsFactor

/-!
# submodular_mms_factor_two

Topic: fair_division   Node: 809500b3326a

Provenance: helper lemma. arXiv:2612.48870 after Theorem 1.2

For two agents, the submodular maximin share factor c_2 equals 3/4.
-/

/-- For k = 2 agents, the submodular maximin share factor is 3/4. -/
theorem submodular_mms_factor_two : submodular_mms_factor 2 = 3 / 4 := by
  unfold submodular_mms_factor
  norm_num
