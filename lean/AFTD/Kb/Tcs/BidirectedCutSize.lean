import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph

/-!
# bidirected_cut_size

Topic: graphs   Node: 68b80cf12d3e

Provenance: formalization of a published result. Source: arXiv:2612.06685

For a bidirected multigraph G on edge type E with [Fintype E] and a vertex set Y : Set V, the cut size of Y is the number of edges with exactly one endpoint in Y.
-/

/-- The number of edges in a bidirected multigraph with exactly one endpoint in the vertex set Y. -/
noncomputable def bidirected_cut_size {V E : Type*} [Fintype E] (G : BidirectedMultigraph V E) (Y : Set V) : ℕ := open Classical in Finset.card (Finset.filter (fun e => (G.src e ∈ Y ∧ G.tgt e ∉ Y) ∨ (G.src e ∉ Y ∧ G.tgt e ∈ Y)) Finset.univ)
