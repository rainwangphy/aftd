import AFTD.Prelude

/-!
# normalized_laplacian

Topic: graphs   Node: 440518e7e3d7

Provenance: formalization of a published result. Source: arXiv:2611.28984 Sec. 2

The normalized Laplacian of a simple graph G on a finite type is the real matrix whose (u, v) entry is 1 if u = v and deg(u) > 0, -1 / Real.sqrt (deg(u) * deg(v)) if u is adjacent to v, and 0 otherwise.
-/

/-- The normalized Laplacian matrix of a simple graph on a finite type. -/
noncomputable def normalized_laplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun u v =>
    if u = v then (if G.degree u = 0 then 0 else 1)
    else if G.Adj u v then -1 / Real.sqrt (G.degree u * G.degree v)
    else 0
