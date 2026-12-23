import AFTD.Prelude

/-!
# is_admissible_edge_irregulator

Topic: graphs   Node: 621a2b9d03f2

Provenance: formalization of a published result. Source: arXiv:2612.33060 Section 3

A simple graph H is an admissible edge irregulator if each of its degree classes induces a clique in H, meaning that any two distinct vertices with the same degree in H are adjacent.
-/

/-- A simple graph is admissible (as an edge-irregulator) if each of its degree classes induces a clique. -/
def is_admissible_edge_irregulator {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : Prop := ∀ x y : V, H.degree x = H.degree y → x ≠ y → H.Adj x y
