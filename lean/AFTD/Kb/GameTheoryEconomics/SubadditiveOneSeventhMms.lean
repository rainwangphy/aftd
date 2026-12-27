import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveMmsGuarantee
import AFTD.Kb.GameTheoryEconomics.MmsSeventhTwoRankSelection
import AFTD.Kb.GameTheoryEconomics.SubadditiveOneSeventhMmsOfTwoRanks

/-!
# subadditive_one_seventh_mms

Topic: fair_division   Node: a311f5deffa7

Provenance: original. Related work: OP-4106. Improves the equal-entitlement MMS bound of arXiv:2612.31277, Corollary 1.2. Section 4 asks for the optimal fraction, which Corollary B.1 restricts to a reciprocal integer.

Open problem: for every number n ≥ 1 of agents with normalized monotone subadditive valuations over finitely many indivisible goods there is a complete allocation in which each agent gets at least one seventh of their maximin share.
-/

theorem subadditive_one_seventh_mms :
    ∀ n : ℕ, 0 < n → subadditive_mms_guarantee (1 / 7) n := by
  exact subadditive_one_seventh_mms_of_two_ranks mms_seventh_two_rank_selection
