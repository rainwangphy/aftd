import AFTD.Prelude
import AFTD.Kb.Tcs.HeapBranchPathGraph
import AFTD.Kb.Tcs.PruningListSite
import AFTD.Kb.Tcs.PruningListSize

/-!
# pruning_list_tree

Topic: graphs   Node: 0b129ae130ec

Provenance: helper lemma. Helper serving OP-3543: the trees of the conjecture's list, as instances of heap_branch_path_graph.

For natural numbers D, Δ, K, s, the simple graph on Fin (D + 1) ⊕ ((i : Fin s) × Fin (pruning_list_size D Δ K s i.val)) equal to heap_branch_path_graph D (Δ - 1) (fun i : Fin s => pruning_list_site D (Δ - 2) i.val) (fun i : Fin s => pruning_list_size D Δ K s i.val): the D-edge path with s roots attached, c = Δ - 2 per site in the order 1, D - 1, 2, D - 2, ..., each root carrying either its complete (Δ - 1)-ary tree, with leaves as far from the path as the nearer end of the path is, or (if pruned) nothing.
-/

/-- The list member with s attached roots: the path with complete (Δ-1)-ary branches after greedy pruning. -/
def pruning_list_tree (D Δ K s : ℕ) : SimpleGraph (Fin (D + 1) ⊕ ((i : Fin s) × Fin (pruning_list_size D Δ K s i.val))) := heap_branch_path_graph D (Δ - 1) (fun i : Fin s => pruning_list_site D (Δ - 2) i.val) (fun i : Fin s => pruning_list_size D Δ K s i.val)
