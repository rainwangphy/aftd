import AFTD.Prelude

/-!
# hoffman_singleton_graph

Topic: graphs   Node: 043227d88f6a

Provenance: formalization of a published result. Source: arXiv:2612.25442:240

The Hoffman-Singleton graph is the 7-regular simple graph on 50 vertices defined as the disjoint union of 25 points and 25 lines over the finite field of 5 elements, with edges connecting points on cyclic orbits of length 5, lines on cyclic orbits of length 5, and incident point-line pairs.
-/

/-- The Hoffman-Singleton graph on 50 vertices, defined via points and lines over ZMod 5. -/
def hoffman_singleton_graph : SimpleGraph ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)) := SimpleGraph.fromRel (fun
  | .inl (x, y), .inl (x', y') => x = x' ∧ y' = y + 1
  | .inr (m, b), .inr (m', b') => m = m' ∧ b' = b + 2
  | .inl (x, y), .inr (m, b) => y = m * x + b
  | .inr _, .inl _ => False)
