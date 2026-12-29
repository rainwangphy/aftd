import AFTD.Prelude

/-!
# steiner_cut_edges

Topic: approximation   Node: d971c3dddd07

Provenance: formalization of a published result. Source: Jain, Combinatorica 21(1):39-60 (2001)

For a finite type V with decidable equality, a simple graph G on V, and a vertex subset S : Finset V, steiner_cut_edges G S is the finite set of edges e in G.edgeFinset with exactly one endpoint in S, namely those e for which there exist u, v : V such that e = s(u, v) and ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S)).
-/

open Classical in
/-- The set of edges in G with exactly one endpoint in S. -/
noncomputable def steiner_cut_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∃ u v, e = s(u, v) ∧ ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S))
