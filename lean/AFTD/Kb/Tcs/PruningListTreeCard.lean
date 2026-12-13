import AFTD.Prelude
import AFTD.Kb.Tcs.PruningListRetained
import AFTD.Kb.Tcs.PruningListSize

/-!
# pruning_list_tree_card

Topic: graphs   Node: b75fab307c72

Provenance: helper lemma. Sanity lemma for the list construction used to state OP-3543.

If pruning_list_retained D Δ K s holds, the vertex type Fin (D + 1) ⊕ ((i : Fin s) × Fin (pruning_list_size D Δ K s i.val)) of pruning_list_tree D Δ K s has exactly D + 1 + K elements.
-/

/-- A retained list member has order D + 1 + K. -/
theorem pruning_list_tree_card (D Δ K s : ℕ) (h : pruning_list_retained D Δ K s) : Fintype.card (Fin (D + 1) ⊕ ((i : Fin s) × Fin (pruning_list_size D Δ K s i.val))) = D + 1 + K := by
  obtain ⟨-, -, -, h⟩ := h
  simp [Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun i => pruning_list_size D Δ K s i) s, h]
