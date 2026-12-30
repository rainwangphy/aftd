import AFTD.Prelude

/-!
# isIncreasingWalk

Topic: graphs   Node: 0f69d1efd02c

Provenance: formalization of a published result. Source: arXiv:2612.43876 Sec. 1

A walk in a graph G is increasing with respect to an edge labeling σ if the sequence of labels of its consecutive edges is strictly increasing.
-/

/-- A walk in G is increasing with respect to edge labeling σ if its edge labels strictly increase. -/
def isIncreasingWalk {V : Type*} {α : Type*} [LT α] {G : SimpleGraph V} {u v : V}
    (σ : G.edgeSet → α) (p : G.Walk u v) : Prop :=
  (p.darts.map (fun d => σ ⟨d.edge, d.adj⟩)).Pairwise (· < ·)
