import AFTD.Prelude
import AFTD.Kb.Tcs.TwoConnectedMarkedConnectedSetBalancedGapBound
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSet

/-!
# two_connected_one_root_connected_set_bound

Topic: graphs   Node: 5ccc2e1414b7

Provenance: helper lemma. Singleton specialization of the marked-set bound for arXiv:2612.00029, Conjecture 51.

In a connected finite graph of order at least three that remains connected after deletion of any one vertex, every vertex belongs to at least one plus n choose two connected vertex sets.
-/

theorem two_connected_one_root_connected_set_bound
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V)
    (hn : 3 ≤ Fintype.card V) (hg : G.Connected)
    (hdel : ∀v : V, (G.induce ({v}ᶜ : Set V)).Connected) :
    1 + (Fintype.card V).choose 2 ≤ connected_vertex_subset_count_through G r := by
  classical
  have heq : connected_vertex_subset_count_through_set G {r} =
      connected_vertex_subset_count_through G r := by
    unfold connected_vertex_subset_count_through_set connected_vertex_subset_count_through
    congr 1
    ext T
    simp
  have h := two_connected_marked_connected_set_balanced_gap_bound G hn hg hdel {r} (by simp)
  have hn' : 1 ≤ Fintype.card V := by omega
  simpa only [Finset.card_singleton, Nat.mod_one, Nat.div_one, Nat.sub_zero,
    Nat.zero_mul, Nat.add_zero, one_mul, Nat.sub_add_cancel hn', heq] using h
