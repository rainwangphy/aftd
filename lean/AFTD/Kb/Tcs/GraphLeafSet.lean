import AFTD.Prelude

/-!
# graph_leaf_set

Topic: combinatorics   Node: e43e5abb9eac

Provenance: formalization of a published result. Source: scout/2612-34985-a-leaf-condition-for-the-bukh-conlon-conjecture.md:290

For a finite type α and a simple graph G on α, graph_leaf_set G is defined as the finite set (Finset α) of vertices v : α such that the degree of v in G is equal to 1.
-/

open Classical in
/-- The Finset of leaves of a simple graph G on a finite type. -/
noncomputable def graph_leaf_set {α : Type*} [Fintype α]
    (G : SimpleGraph α) : Finset α := Finset.univ.filter (fun v => G.degree v = 1)
