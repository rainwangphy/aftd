import AFTD.Prelude
import AFTD.Kb.Tcs.TwoConnectedMu
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSet
import AFTD.Kb.Tcs.Conjecture51TwoConnectedRootContainingSubgraphs

/-!
# conjecture_51_half_order_subset

Topic: graphs   Node: c09ab955a268

Provenance: formalization of a published result. Source: arXiv:2612.00029 Lemma 52(a)

Let B be a 2-connected finite simple graph on a finite vertex type V, and let S be a nonempty finset of vertices with |V| ≤ 2 * |S|. Then the number of connected induced vertex subsets of B containing S is at least 1 + μ_{|S|}(|V| - |S|).
-/

/-- Conjecture 51 holds when |S| ≥ |V| / 2 (arXiv:2612.00029, Lemma 52(a)). -/
theorem conjecture_51_half_order_subset
    {V : Type*} [Fintype V] [DecidableEq V] (B : SimpleGraph V)
    (hconn : B.Connected)
    (hdel : ∀ v : V, (B.induce ({v}ᶜ : Set V)).Connected)
    (S : Finset V) (hs : S.Nonempty)
    (hhalf : Fintype.card V ≤ 2 * S.card) :
    1 + two_connected_mu S.card (Fintype.card V - S.card) ≤
      connected_vertex_subset_count_through_set B S := conjecture_51_two_connected_root_containing_subgraphs B hconn hdel S hs
