import AFTD.Prelude
import AFTD.Kb.Tcs.PruningListSite
import AFTD.Kb.Tcs.GreedyPrunedRoots

/-!
# pruning_list_size

Topic: graphs   Node: 40057cc2a3ec

Provenance: helper lemma. Helper serving OP-3543: the branch sizes of the conjecture's list construction.

pruning_list_size D Δ K s i, for natural numbers D, Δ, K, s, i, is the number of vertices of the branch at root i in the list member with s roots. With h r = min (pruning_list_site D (Δ - 2) r) (D - pruning_list_site D (Δ - 2) r) - 1 (the height at root r) and full r = ∑ k ∈ Finset.range (h r + 1), (Δ - 1) ^ k (the order of the complete (Δ - 1)-ary tree of height h r), let P = greedy_pruned_roots (D + 1 + K) (fun r => full r - 1) L (D + 1 + ∑ r ∈ Finset.range s, full r), where L is List.range s sorted (List.insertionSort) by the relation 'r before t iff h t < h r, or h t = h r and r ≤ t' (decreasing height, ties by attachment order). The value is 1 if i ∈ P and full i otherwise.
-/

/-- Order of the branch at root i after the greedy pruning pass with s attached roots and target order D + 1 + K. -/
def pruning_list_size (D Δ K s i : ℕ) : ℕ := let h : ℕ → ℕ := fun r => min (pruning_list_site D (Δ - 2) r) (D - pruning_list_site D (Δ - 2) r) - 1; let full : ℕ → ℕ := fun r => ∑ k ∈ Finset.range (h r + 1), (Δ - 1) ^ k; if i ∈ greedy_pruned_roots (D + 1 + K) (fun r => full r - 1) ((List.range s).insertionSort fun r t => h t < h r ∨ (h t = h r ∧ r ≤ t)) (D + 1 + ∑ r ∈ Finset.range s, full r) then 1 else full i
