import AFTD.Prelude

/-!
# FlowerSnark5Vertex

Topic: graphs   Node: 4470e386b51c

Provenance: formalization of a published result. Source: arXiv:2612.24444

The 20 vertices of the flower snark J5, consisting of 5 star centers a_i and 15 leaves b_i, c_i, d_i for i in Fin 5.
-/

/-- The vertex type of the flower snark J5, consisting of 5 star centers a_i and 15 leaves b_i, c_i, d_i. -/
inductive FlowerSnark5Vertex : Type | a (i : Fin 5) : FlowerSnark5Vertex
  | b (i : Fin 5) : FlowerSnark5Vertex
  | c (i : Fin 5) : FlowerSnark5Vertex
  | d (i : Fin 5) : FlowerSnark5Vertex
  deriving DecidableEq, Fintype
