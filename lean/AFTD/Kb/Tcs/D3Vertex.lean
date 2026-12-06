import AFTD.Prelude

/-!
# D3Vertex

Topic: graphs   Node: f33741b2e576

Provenance: formalization of a published result. Source: arXiv:2612.05704 Section 3.1

The 2p+10 vertices of the oriented graph D_3(T, p) constructed in Subsection 3.1 of arXiv:2612.05704, partitioned into 5 clones of vertex 1 (a1), 4 clones of vertex 3 (b1), p clones of vertex 2 (a2), p-1 clones of vertex 3 (b2), and two special clones c (prototype 3) and d (prototype 1).
-/

/-- The vertex set of D_3(T, p) on 2p+10 vertices -/
inductive D3Vertex (p : ℕ) | a1 (j : Fin 5)
  | b1 (m : Fin 4)
  | a2 (l : Fin p)
  | b2 (m : Fin (p - 1))
  | c
  | d
  deriving DecidableEq, Fintype
