import AFTD.Prelude
import AFTD.Kb.Tcs.DeletionGraphHasLocalPattern

/-!
# deletion_graph_has_local_pattern_bot_order_eq_zero

Topic: combinatorics   Node: 7078b5625d2b

Provenance: helper lemma. sanity lemma for deletion_graph_has_local_pattern

Sanity check: the empty deletion graph satisfies the local criterion deletion_graph_has_local_pattern only for a = 0.
-/

theorem deletion_graph_has_local_pattern_bot_order_eq_zero {V : Type*} (a f₀ : ℕ)
    (h : deletion_graph_has_local_pattern (⊥ : SimpleGraph V) a f₀) : a = 0 := by
  obtain ⟨U, hU, hiso, -⟩ := h
  rw [← hU, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨w, -, hw⟩ := hiso u hu
  exact hw
