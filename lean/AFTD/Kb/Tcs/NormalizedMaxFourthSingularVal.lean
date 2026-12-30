import AFTD.Prelude

/-!
# normalized_max_fourth_singular_val

Topic: graphs   Node: 5aa9fa7e01bb

Provenance: formalization of a published result. Source: arXiv:2612.43386:124

The normalized maximum fourth singular value supremum of finite simple graphs c_4^* is the supremum over all natural numbers n ≥ 4 of the supremum over all simple graphs G on Fin n of the fourth singular value of the adjacency matrix (given by LinearMap.singularValues of Matrix.toEuclideanLin (SimpleGraph.adjMatrix ℝ G) at index 3, in non-increasing order) divided by n.
-/

/-- The normalized maximum fourth singular value supremum c_4^* of graphs. -/
noncomputable def normalized_max_fourth_singular_val : ℝ := ⨆ n ≥ 4, (⨆ (G : SimpleGraph (Fin n)),
  letI : DecidableRel G.Adj := Classical.decRel _
  LinearMap.singularValues (Matrix.toEuclideanLin (SimpleGraph.adjMatrix ℝ G)) 3) / (n : ℝ)
