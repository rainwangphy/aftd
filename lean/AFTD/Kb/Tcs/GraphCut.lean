import AFTD.Prelude

/-!
# graph_cut

Topic: graphs   Node: 7d75dea1b196

Provenance: formalization of a published result. Source: arXiv:2612.13221, Section 1

For a finite simple graph G on a finite vertex type V with decidable equality and decidable adjacency, and a finset S of vertices, graph_cut G S is the number of edges between S and Sᶜ, given by the cardinality of G.interedges S Sᶜ.
-/

open Finset in
/-- The edge cut between S and its complement Sᶜ in a finite graph G. -/
def graph_cut {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ := #(G.interedges S Sᶜ)
