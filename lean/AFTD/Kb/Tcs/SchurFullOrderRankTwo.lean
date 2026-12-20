import AFTD.Prelude
import AFTD.Kb.Tcs.ToroidalRank
import AFTD.Kb.Tcs.IsToroidal

/-!
# schur_full_order_rank_two

Topic: quantum   Node: b8b8d02a8d17

Provenance: original. Related work: arXiv:2003.14405 Proposition 13

Every positive definite complex 2 by 2 correlation matrix C with diagonal entries equal to 1 that is toroidal has toroidal rank at least 2.
-/

open scoped ComplexOrder BigOperators in
/-- Every positive definite toroidal correlation matrix of order 2 has toroidal rank at least 2. -/
theorem schur_full_order_rank_two (C : Matrix (Fin 2) (Fin 2) ℂ)
    (hdef : C.PosDef) (hdiag : ∀ i, C i i = 1) (htor : is_toroidal C) :
    2 ≤ toroidal_rank C := by
  have _ := hdiag
  have hmem : toroidal_rank C ∈ {N : ℕ | ∃ (p : Fin N → ℝ) (u : Fin N → Fin 2 → ℂ),
      (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧ (∀ j k, ‖u j k‖ = 1) ∧
      C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))} :=
    Nat.sInf_mem htor
  rcases hmem with ⟨p, u, hp, hsum, hu, hC⟩
  by_contra! hlt
  interval_cases toroidal_rank C
  · simp only [Fin.sum_univ_zero] at hC
    have hpos : 0 < C 0 0 := hdef.diag_pos (i := 0)
    rw [hC] at hpos
    exact lt_irrefl 0 hpos
  · rw [Fin.sum_univ_one] at hC
    let x : Fin 2 → ℂ := ![-star (u 0 1), star (u 0 0)]
    have hx : x ≠ 0 := by
      intro heq
      have h1 : x 1 = 0 := congr_fun heq 1
      simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have hu0 : u 0 0 = 0 := by
        rw [← star_star (u 0 0), h1, star_zero]
      have hnorm := hu 0 0
      rw [hu0, norm_zero] at hnorm
      norm_num at hnorm
    have hdot : dotProduct (star (u 0)) x = 0 := by
      simp only [x, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
      ring
    have hCx : Matrix.mulVec C x = 0 := by
      rw [hC, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hdot]
      simp
    have hpos : 0 < dotProduct (star x) (Matrix.mulVec C x) :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hdef).2 hx
    rw [hCx, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
