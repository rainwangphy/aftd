import AFTD.Prelude

/-!
# is_even_cycle

Topic: graphs   Node: 5e99ddad9053

Provenance: formalization of a published result. Source: arXiv:2611.41240 Section 1

A subgraph C of a finite simple graph G is an even cycle if it is connected, 2-regular, and has an even number of vertices.
-/

/-- A subgraph C of G is an even cycle if it is connected, 2-regular, and has an even number of vertices. -/
def is_even_cycle {V : Type*} [Fintype V] (G : SimpleGraph V) (C : G.Subgraph) : Prop := open Classical in C.coe.Connected ∧ (∀ v : C.verts, C.coe.degree v = 2) ∧ Even (Nat.card C.verts)
