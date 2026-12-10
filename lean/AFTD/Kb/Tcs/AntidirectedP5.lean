import AFTD.Prelude

/-!
# antidirected_p5

Topic: graphs   Node: e6611cecb2d1

Provenance: formalization of a published result. Source: arXiv:2612.11938:250

The antidirected path on 5 vertices is the orientation of the path P5 on vertices 0, 1, 2, 3, 4 with arcs (0,1), (2,1), (2,3), and (4,3), so that every vertex is a source or a sink.
-/

/-- The antidirected orientation of the 5-vertex path P5. -/
def antidirected_p5 : Digraph (Fin 5) where
  Adj u v := (u.val = 0 ∧ v.val = 1) ∨
             (u.val = 2 ∧ v.val = 1) ∨
             (u.val = 2 ∧ v.val = 3) ∨
             (u.val = 4 ∧ v.val = 3)
