import AFTD.Prelude

/-!
# polymod_mul_rank_le

Topic: algebraic_complexity   Node: 8b267fe9e942

Provenance: helper lemma. step towards op_4338_paper_bounds

For a polynomial P over ZMod 2, a degree d and a natural number r, polymod_mul_rank_le P d r is the proposition that multiplication in the quotient ring ZMod 2[x]/(P) (written in the basis 1, x, ..., x^(d-1), so that the structure constants are the coefficients of X^i * X^j mod P) has bilinear rank at most r: there are r by d matrices U, V, W over ZMod 2 whose induced bilinear map reproduces the coefficient of x^k in the remainder of X^i * X^j modulo P for all i, j, k < d.
-/

/-- Bilinear rank of multiplication in ZMod 2[x]/(P) in the monomial basis, with explicit dimension d. -/
def polymod_mul_rank_le (P : Polynomial (ZMod 2)) (d r : ℕ) : Prop := ∃ (U V W : Matrix (Fin r) (Fin d) (ZMod 2)),
    ∀ (i j k : Fin d),
      (∑ u : Fin r, W u k * U u i * V u j) =
        (Polynomial.modByMonic (Polynomial.X ^ (i : ℕ) * Polynomial.X ^ (j : ℕ)) P).coeff (k : ℕ)
