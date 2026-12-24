import AFTD.Prelude

/-!
# trunc_poly_boundary_rank_le

Topic: algebraic_complexity   Node: b79bfdd50156

Provenance: helper lemma. step towards op_4338_paper_bounds

For s and r natural numbers, trunc_poly_boundary_rank_le s r is the proposition that the boundary map J_{s,s} over ZMod 2 -- inputs: the s lowest coefficients of a first block A0 together with the s coefficients of a second block A1; outputs: A0*B0 mod x^s together with the cross term A0*B1 + A1*B0 mod x^s -- has tensor rank at most r. Matrix form: there are r by 2s matrices U, V, W over ZMod 2 with sum_u W u t * U u i * V u j equal to 1 if t < s and i,j < s and i+j = t, or if t >= s and the cross-term index matches, and 0 otherwise.
-/

/-- Boundary tensor J_{s,s} over ZMod 2: low part of A0*B0 and the cross term, rank at most r. -/
def trunc_poly_boundary_rank_le (s r : ℕ) : Prop := ∃ (U V W : Matrix (Fin r) (Fin (2 * s)) (ZMod 2)),
    ∀ (i j t : Fin (2 * s)),
      (∑ u : Fin r, W u t * U u i * V u j) =
        (if (t : ℕ) < s then
            (if (i : ℕ) < s ∧ (j : ℕ) < s ∧ (i : ℕ) + (j : ℕ) = (t : ℕ) then (1 : ZMod 2) else 0)
         else
            (if (((i : ℕ) < s ∧ s ≤ (j : ℕ) ∧ (i : ℕ) + ((j : ℕ) - s) = (t : ℕ) - s) ∨
                 ((j : ℕ) < s ∧ s ≤ (i : ℕ) ∧ ((i : ℕ) - s) + (j : ℕ) = (t : ℕ) - s))
              then (1 : ZMod 2) else 0))
