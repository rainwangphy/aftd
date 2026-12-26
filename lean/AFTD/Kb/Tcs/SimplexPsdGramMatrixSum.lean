import AFTD.Prelude

/-!
# simplex_psd_gram_matrix_sum

Topic: combinatorics   Node: 72f8b1d70138

Provenance: helper lemma. arXiv:2612.41028 Theorem 3

Let q ≥ 2 be an integer, and let E_F, β, k be real numbers. Then the sum of all entries of the q × q real matrix M_{r,s} = E_F / q^2 + (β*k / q)*(δ_{r,s} - 1/q) equals E_F.
-/

/-- The sum of all entries of the q × q simplex Gram lift matrix equals E_F. -/
theorem simplex_psd_gram_matrix_sum (q : ℕ) (hq : 2 ≤ q) (E_F β k : ℝ) :
    let M : Matrix (Fin q) (Fin q) ℝ := fun r s =>
      E_F / (q : ℝ)^2 + (β * k / (q : ℝ)) * ((if r = s then (1 : ℝ) else 0) - 1 / (q : ℝ))
    ∑ r : Fin q, ∑ s : Fin q, M r s = E_F := by
  dsimp only
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub,
    Finset.sum_ite_eq, Finset.sum_const]
  field_simp
  ring
