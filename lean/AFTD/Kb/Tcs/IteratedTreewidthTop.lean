import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedTreewidth
import AFTD.Kb.Tcs.IteratedTreewidthLeZeroTop
import AFTD.Kb.Tcs.IteratedTreewidthLe

/-!
# iterated_treewidth_top

Topic: graphs   Node: 330d1ef29b6f

Provenance: helper lemma. arXiv:2612.04784 Section 1.1 -- Iterated Treewidth

Every finite complete graph has iterated treewidth 0.
-/

/-- The iterated treewidth of a finite complete graph is 0. -/
theorem iterated_treewidth_top {V : Type*} [Fintype V] :
    iterated_treewidth (⊤ : SimpleGraph V) = 0 := bot_unique (biInf_le Nat.cast (iterated_treewidth_le_zero_top Finset.univ))
