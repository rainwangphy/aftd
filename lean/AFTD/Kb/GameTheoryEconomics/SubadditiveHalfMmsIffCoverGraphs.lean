import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsIffBlockSelection
import AFTD.Kb.GameTheoryEconomics.MmsCoverGraphsNecessary
import AFTD.Kb.GameTheoryEconomics.MmsCoverGraphsSufficient
import AFTD.Kb.GameTheoryEconomics.MmsCoverGraphs
import AFTD.Kb.GameTheoryEconomics.MmsBlockSelection
import AFTD.Kb.GameTheoryEconomics.SubadditiveMmsGuarantee

/-!
# subadditive_half_mms_iff_cover_graphs

Topic: fair_division   Node: 1595d43c76b2

Provenance: helper lemma. Equivalent combinatorial formulation for the campaign on OP-4106 from arXiv:2612.31277 §4. The graph condition combines a failure of cooperative coloring with disjoint covers for each choice of one class per color.

For any positive number n of agents the universal half-MMS guarantee for normalized monotone subadditive valuations is equivalent to the existence of disjoint-cover graphs mms_cover_graphs n.
-/

theorem subadditive_half_mms_iff_cover_graphs {n : ℕ} (hn : 0 < n) :
    subadditive_mms_guarantee (1 / 2) n ↔ mms_cover_graphs n := (subadditive_half_mms_iff_block_selection hn).trans
    ⟨mms_cover_graphs_necessary,mms_cover_graphs_sufficient⟩
