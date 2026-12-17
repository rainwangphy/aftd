import AFTD.Prelude

/-!
# simple_graph_is_complete_model

Topic: graphs   Node: 248ec505abce

Provenance: formalization of a published result. Source: scout/2612-26943-3t-2-colours-suffice.md:113

A finite set 𝒳 : Finset (Finset V) of finite vertex sets in a simple graph G is a complete model in G if: (1) for every X ∈ 𝒳, X is nonempty and the induced subgraph G.induce (X : Set V) is connected; (2) for all X ∈ 𝒳 and Y ∈ 𝒳 with X ≠ Y, Disjoint X Y; and (3) for all X ∈ 𝒳 and Y ∈ 𝒳 with X ≠ Y, there exist x ∈ X and y ∈ Y such that G.Adj x y.
-/

/-- A family of pairwise disjoint connected vertex subsets that pairwise touch in a simple graph. -/
def simple_graph_is_complete_model {V : Type*} (G : SimpleGraph V) (𝒳 : Finset (Finset V)) : Prop := (∀ X ∈ 𝒳, X.Nonempty ∧ (G.induce (X : Set V)).Connected) ∧
    (∀ X ∈ 𝒳, ∀ Y ∈ 𝒳, X ≠ Y → Disjoint X Y) ∧
    (∀ X ∈ 𝒳, ∀ Y ∈ 𝒳, X ≠ Y → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
