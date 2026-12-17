import AFTD.Prelude

/-!
# simple_graph_is_nonprime_factorable

Topic: graphs   Node: 0070c4994665

Provenance: formalization of a published result. Source: arXiv:2512.24864, Section 3; arXiv:2612.17585

A simple graph G on a finite vertex set V is nonprime factorable if G is connected and there exist simple graphs H and K on V such that the integer adjacency matrix of G equals the product of the integer adjacency matrices of H and K, with neither H nor K being 1-regular (a perfect matching).
-/

open scoped Classical in
/-- A connected simple graph is nonprime factorable if its integer adjacency matrix factors as the product of two simple graphs neither of which is 1-regular. -/
def simple_graph_is_nonprime_factorable {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := G.Connected ∧ ∃ H K : SimpleGraph V,
    G.adjMatrix ℤ = H.adjMatrix ℤ * K.adjMatrix ℤ ∧
    ¬ H.IsRegularOfDegree 1 ∧
    ¬ K.IsRegularOfDegree 1
