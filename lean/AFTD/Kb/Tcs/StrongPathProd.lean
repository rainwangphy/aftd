import AFTD.Prelude

/-!
# strongPathProd

Topic: combinatorics   Node: 9ee1a69466eb

Provenance: formalization of a published result. Source: arXiv:2612.06458 Sec. 5

The strong product of path graphs P_m and P_n on vertices Fin m × Fin n, where two distinct vertices are adjacent if in each coordinate they are either equal or adjacent in the path graph.
-/

/-- The strong product of two path graphs P_m and P_n. -/
def strongPathProd (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj x y := ((SimpleGraph.pathGraph m).Adj x.1 y.1 ∨ x.1 = y.1) ∧
             ((SimpleGraph.pathGraph n).Adj x.2 y.2 ∨ x.2 = y.2) ∧ x ≠ y
  symm.symm x y := by
    simp only [SimpleGraph.adj_comm, eq_comm, ne_eq]
    tauto
