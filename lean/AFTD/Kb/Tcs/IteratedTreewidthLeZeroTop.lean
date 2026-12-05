import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedTreewidthLe

/-!
# iterated_treewidth_le_zero_top

Topic: graphs   Node: 9a20a176fceb

Provenance: helper lemma. Sanity lemma for iterated_treewidth_le (arXiv:2612.04784 (Iterated Treewidth), Sec. 1.1: complete graphs have itw 0).

Sanity lemma: every vertex set of a complete graph has iterated treewidth 0.
-/

theorem iterated_treewidth_le_zero_top {V : Type*} (S : Finset V) :
    iterated_treewidth_le (⊤ : SimpleGraph V) 0 S := by
  exact fun _ _ _ _ h => h
