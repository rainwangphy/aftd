import AFTD.Prelude

/-!
# simple_graph_odd_cycle_transversal_number

Topic: graphs   Node: 0c825cf6570c

Provenance: formalization of a published result. Source: arXiv:2612.26071 Section 6

The odd cycle transversal number tau_odd(G) of a finite graph G is the minimum cardinality of a vertex set T such that G - T is bipartite.
-/

open Classical in
/-- The odd cycle transversal number of a finite graph. -/
noncomputable def simple_graph_odd_cycle_transversal_number {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := sInf {n : ℕ | ∃ T : Finset V, (G.induce (Tᶜ : Set V)).IsBipartite ∧ T.card = n}
