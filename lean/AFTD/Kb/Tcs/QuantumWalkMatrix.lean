import AFTD.Prelude
import AFTD.Kb.Tcs.NormalizedLaplacian

/-!
# quantum_walk_matrix

Topic: graphs   Node: dcf50503dc13

Provenance: formalization of a published result. Source: arXiv:2611.28984 Sec. 2

For a simple graph G and real time t, the continuous-time quantum walk transition matrix U(t) associated with the normalized Laplacian is exp(i * t * L).
-/

/-- The continuous-time quantum walk transition matrix U(t) = exp(i * t * L) for the normalized Laplacian. -/
noncomputable def quantum_walk_matrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) : Matrix V V ℂ :=
  NormedSpace.exp (Complex.I • (t : ℂ) • (normalized_laplacian G).map (algebraMap ℝ ℂ))
