import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedSignedMultigraph

/-!
# bidirected_signed_multigraph_is_edge_connected

Topic: graphs   Node: 42162636ce0b

Provenance: formalization of a published result. Source: arXiv:2612.06685, Section 2

Given a bidirected signed multigraph G on finite vertex type V and finite edge type E with decidable equality on V, G is k-edge-connected if 2 ≤ Fintype.card V and for every non-empty proper finset S : Finset V (meaning S.Nonempty and S ≠ Finset.univ), the number of edges e in Finset.univ whose endpoints satisfy (G.end1 e ∈ S) ≠ (G.end2 e ∈ S) is at least k.
-/

/-- A multigraph is k-edge-connected if 2 <= |V| and every non-empty proper vertex cut has at least k crossing edges. -/
def bidirected_signed_multigraph_is_edge_connected {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : BidirectedSignedMultigraph V E) (k : ℕ) : Prop := 2 ≤ Fintype.card V ∧
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    k ≤ (Finset.filter (fun e => (G.end1 e ∈ S) ≠ (G.end2 e ∈ S)) Finset.univ).card
