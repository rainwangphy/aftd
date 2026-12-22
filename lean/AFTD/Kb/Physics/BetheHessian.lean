import AFTD.Prelude

/-!
# bethe_hessian

Topic: statistical_mechanics   Node: 9ea75506f41a

Provenance: formalization of a published result. Source: arXiv:1609.08269, Theorem 2.2

The symmetric Bethe Hessian matrix H on a graph G with edge weights w : Sym2 V → ℝ on unordered pairs of vertices is defined by H_ii = 1 + ∑ k ∈ G.neighborFinset i, (p(s(i, k))^2 / (1 - p(s(i, k))^2)) on the diagonal, and off-diagonal H_ij = -p(s(i, j)) / (1 - p(s(i, j))^2) when G.Adj i j and 0 otherwise, where p(e) = w(e) / (1 + w(e)).
-/

/-- The symmetric Bethe Hessian operator on a graph with given edge weights. -/
noncomputable def bethe_hessian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) : Matrix V V ℝ := open scoped Classical BigOperators in
  fun i j =>
    if i = j then
      1 + ∑ k ∈ G.neighborFinset i,
        let p := w s(i, k) / (1 + w s(i, k))
        p ^ 2 / (1 - p ^ 2)
    else if G.Adj i j then
      let p := w s(i, j) / (1 + w s(i, j))
      (-p / (1 - p ^ 2))
    else
      0
