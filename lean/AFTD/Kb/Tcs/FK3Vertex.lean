import AFTD.Prelude

/-!
# FK3Vertex

Topic: graphs   Node: 3451b09895c4

Provenance: formalization of a published result. Source: arXiv:2612.38727 Section 2

The vertex type of the hypergraph F_{k,3}, consisting of six core vertices, one special vertex x, k - 3 vertices in Z, 2(k - 4) vertices in T_0 and T_1, and 8(k - 2) vertices in P_i and Q_i for i in {0, 1, 2, 3}.
-/

/-- The vertex type of the 20-edge hypergraph F_{k,3}. -/
inductive FK3Vertex (k : ℕ) where
  | core (i : Fin 6)
  | x
  | z (j : Fin (k - 3))
  | t (i : Fin 2) (j : Fin (k - 4))
  | p (i : Fin 4) (j : Fin (k - 2))
  | q (i : Fin 4) (j : Fin (k - 2))
  deriving DecidableEq, Fintype
