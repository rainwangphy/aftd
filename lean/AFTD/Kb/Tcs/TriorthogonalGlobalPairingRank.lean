import AFTD.Prelude

/-!
# triorthogonal_global_pairing_rank

Topic: information   Node: e5c73c8b056b

Provenance: formalization of a published result. Source: arXiv:2612.41005, Section II-B, equation (4). Use every check row and every binary vector of the common kernel as spanning families in place of bases. Independent variables for redundant checks parametrize the same generic check after an invertible linear substitution. Use diagonal entry one for zero columns as in Section II-B.

For implicit natural h, k, n and explicit binary matrices B with h rows and L with k rows, both with n columns, define triorthogonal_global_pairing_rank B L as the matrix rank over K = FractionRing (MvPolynomial (Fin h) (ZMod 2)). Rows are indexed by Fin h. Columns are indexed by all binary vectors y of length n satisfying B.mulVec y = 0 and L.mulVec y = 0. The entry in row j and column y is the sum over i in Fin n of the product B j i times y i divided by d i in K. Here d i is 1 if the entire column i of B is zero, and otherwise the sum over r in Fin h of B r i times the r-th variable X r. Binary coefficients are mapped to K by the canonical ring map.
-/

noncomputable def triorthogonal_global_pairing_rank
    {h k n : ℕ} (B : Matrix (Fin h) (Fin n) (ZMod 2))
    (L : Matrix (Fin k) (Fin n) (ZMod 2)) :
    ℕ := by
  classical
  let R := MvPolynomial (Fin h) (ZMod 2)
  let K := FractionRing R
  let f := algebraMap (ZMod 2) K
  let x := fun j : Fin h => algebraMap R K (MvPolynomial.X j)
  let d := fun i : Fin n =>
    if ∀ r, B r i = 0 then (1 : K) else ∑ r : Fin h, f (B r i) * x r
  let Y := {y : Fin n → ZMod 2 // B.mulVec y = 0 ∧ L.mulVec y = 0}
  exact (Matrix.of fun (j : Fin h) (y : Y) =>
    ∑ i : Fin n, f (B j i) * f (y.val i) / d i).rank
