import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoAgentSubmodularLotteryMmsBound

/-!
# two_agent_submodular_lottery_mms_bound_at_one

Topic: fair_division   Node: 952d80836b94

Provenance: helper lemma. OP-3523

At curvature κ = 1, the lottery MMS bound function B_κ evaluates to 5/6 at α = 0 and to 3/4 at α = 2/3.
-/

/-- At curvature κ = 1, B_1(0) = 5/6 and B_1(2/3) = 3/4. -/
theorem two_agent_submodular_lottery_mms_bound_at_one :
    two_agent_submodular_lottery_mms_bound 1 0 = 5 / 6 ∧
    two_agent_submodular_lottery_mms_bound 1 (2 / 3) = 3 / 4 := by
  unfold two_agent_submodular_lottery_mms_bound
  norm_num
