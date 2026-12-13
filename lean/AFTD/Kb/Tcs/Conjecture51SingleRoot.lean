import AFTD.Prelude
import AFTD.Kb.Tcs.TwoConnectedMu
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSet
import AFTD.Kb.Tcs.Conjecture51TwoConnectedRootContainingSubgraphs

/-!
# conjecture_51_single_root

Topic: graphs   Node: 44bff28e9467

Provenance: formalization of a published result. Source: arXiv:2612.00029 Lemma 52(b)

In any 2-connected finite simple graph B on at least 3 vertices, any single vertex v belongs to at least 1 + μ_1(|V| - 1) connected induced vertex subsets.
-/

/-- Conjecture 51 holds for a single marked vertex in any 2-connected graph of order at least 3 (arXiv:2612.00029, Lemma 11(a) and Lemma 52(b)). -/
theorem conjecture_51_single_root
    {V : Type*} [Fintype V] [DecidableEq V] (B : SimpleGraph V)
    (hsize : 3 ≤ Fintype.card V)
    (hconn : B.Connected)
    (hdel : ∀ v : V, (B.induce ({v}ᶜ : Set V)).Connected)
    (v : V) :
    1 + two_connected_mu 1 (Fintype.card V - 1) ≤
      connected_vertex_subset_count_through_set B {v} := by
  have _ := hsize
  have hs : ({v} : Finset V).Nonempty := Finset.singleton_nonempty v
  have hcard : ({v} : Finset V).card = 1 := Finset.card_singleton v
  have h := conjecture_51_two_connected_root_containing_subgraphs B hconn hdel {v} hs
  rw [hcard] at h
  exact h
