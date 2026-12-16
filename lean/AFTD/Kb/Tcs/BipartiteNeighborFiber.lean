import AFTD.Prelude

/-!
# bipartite_neighbor_fiber

Topic: learning   Node: cb106d891029

Provenance: formalization of a published result. Source: arXiv:2612.17912, Section 2.1

For a relation E : U → V → Prop representing a bipartite graph, a finite subset B ⊆ V, a vertex x ∈ U, and a boolean α, bipartite_neighbor_fiber E B x α is the subset of vertices v ∈ B such that E x v holds if α is true and ¬ E x v holds if α is false.
-/

/-- The α-neighborhood fiber of x in B in a bipartite graph. -/
noncomputable def bipartite_neighbor_fiber {U V : Type*} (E : U → V → Prop) (B : Finset V) (x : U) (α : Bool) : Finset V := open scoped Classical in B.filter fun v => cond α (E x v) (¬ E x v)
