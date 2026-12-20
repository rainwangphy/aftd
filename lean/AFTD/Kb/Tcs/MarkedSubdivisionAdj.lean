import AFTD.Prelude

/-!
# marked_subdivision_adj

Topic: graphs   Node: abffa60861ce

Provenance: formalization of a published result. Source: arXiv:2612.24884

Two vertices in the marked subdivision are adjacent if they are the marked pair u, v, or if one is an original vertex incident to the subdivided edge vertex.
-/

/-- Adjacency relation for the marked subdivision graph with direct edge uv. -/
def marked_subdivision_adj {V : Type*} [DecidableEq V] (H : SimpleGraph V) (u v : V)
    (x y : V ⊕ H.edgeSet) : Prop := match x, y with
  | Sum.inl x, Sum.inl y => (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  | Sum.inl x, Sum.inr e => x ∈ (e : Sym2 V)
  | Sum.inr e, Sum.inl y => y ∈ (e : Sym2 V)
  | Sum.inr _, Sum.inr _ => False
