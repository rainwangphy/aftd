import AFTD.Prelude

/-!
# simple_graph_is_factorable

Topic: graphs   Node: f5100870b936

Provenance: formalization of a published result. Source: arXiv:2612.17585, Section 1

A simple graph G on a finite vertex set V is matrix-product factorable if its real adjacency matrix factors as the product of the real adjacency matrices of two simple graphs H and K on V.
-/

open scoped Classical in
/-- A simple graph is matrix-product factorable if its real adjacency matrix is the product of two simple graphs' adjacency matrices. -/
def simple_graph_is_factorable {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := ∃ H K : SimpleGraph V, G.adjMatrix ℝ = H.adjMatrix ℝ * K.adjMatrix ℝ
