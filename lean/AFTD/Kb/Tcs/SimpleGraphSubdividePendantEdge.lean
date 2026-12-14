import AFTD.Prelude

/-!
# simple_graph_subdivide_pendant_edge

Topic: graphs   Node: b89f4814bc54

Provenance: formalization of a published result. Source: arXiv:2612.08785 Section 2.1

The simple graph on V ⊕ Unit obtained from G by subdividing the edge uv once, introducing a new vertex inr ().
-/

/-- The simple graph on V ⊕ Unit obtained from G by subdividing the pendant edge uv once. -/
def simple_graph_subdivide_pendant_edge {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) : SimpleGraph (V ⊕ Unit) := SimpleGraph.fromRel (fun x y => match x, y with
    | Sum.inl x', Sum.inl y' => G.Adj x' y' ∧ ¬ (x' = u ∧ y' = v) ∧ ¬ (x' = v ∧ y' = u)
    | Sum.inl x', Sum.inr () => x' = u ∨ x' = v
    | Sum.inr (), Sum.inl y' => y' = u ∨ y' = v
    | Sum.inr (), Sum.inr () => False)
