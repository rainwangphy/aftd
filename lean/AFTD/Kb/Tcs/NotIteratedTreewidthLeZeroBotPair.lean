import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedTreewidthLe

/-!
# not_iterated_treewidth_le_zero_bot_pair

Topic: graphs   Node: 1a17227d0d9d

Provenance: helper lemma. Sanity lemma for iterated_treewidth_le (arXiv:2612.04784 (Iterated Treewidth), Sec. 1.1).

Sanity lemma: the edgeless graph on two vertices does not have iterated treewidth 0.
-/

theorem not_iterated_treewidth_le_zero_bot_pair :
    ¬ iterated_treewidth_le (⊥ : SimpleGraph (Fin 2)) 0 Finset.univ := by
  intro h
  exact h (by simp : (0 : Fin 2) ∈ ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)))
    (by simp : (1 : Fin 2) ∈ ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))) (by decide)
