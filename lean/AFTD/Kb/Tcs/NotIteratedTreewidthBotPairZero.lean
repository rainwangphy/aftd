import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedTreewidth
import AFTD.Kb.Tcs.NotIteratedTreewidthLeZeroBotPair
import AFTD.Kb.Tcs.IteratedTreewidthLe

/-!
# not_iterated_treewidth_bot_pair_zero

Topic: graphs   Node: 706d2cb18dfe

Provenance: helper lemma. arXiv:2612.04784 Section 1.1 -- Iterated Treewidth

The edgeless graph on two vertices does not have iterated treewidth 0.
-/

/-- The iterated treewidth of the edgeless graph on two vertices is nonzero. -/
theorem not_iterated_treewidth_bot_pair_zero :
    iterated_treewidth (⊥ : SimpleGraph (Fin 2)) ≠ 0 := by
  intro h
  have h1 : (1 : ℕ∞) ≤ iterated_treewidth (⊥ : SimpleGraph (Fin 2)) := by
    unfold iterated_treewidth
    apply le_iInf
    intro k
    apply le_iInf
    intro hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact not_iterated_treewidth_le_zero_bot_pair hk
    exact Nat.cast_le.mpr (Nat.pos_of_ne_zero hk0)
  rw [h] at h1
  revert h1
  decide
