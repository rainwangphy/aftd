import AFTD.Prelude

/-!
# is_rooted_graph_iso

Topic: graphs   Node: 6abdc1f8e823

Provenance: formalization of a published result. Source: arXiv:2611.28984 Sec. 5

Two graphs G and H with designated vertices r and s are isomorphic as rooted graphs if there exists a graph isomorphism from G to H that maps r to s.
-/

/-- Two simple graphs with designated root vertices are isomorphic as rooted graphs. -/
def is_rooted_graph_iso {V W : Type*} (G : SimpleGraph V) (r : V) (H : SimpleGraph W) (s : W) : Prop :=
  ∃ f : G ≃g H, f r = s
