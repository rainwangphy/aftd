import AFTD.Prelude

/-!
# matrix_pseudo_inv_sqrt

Topic: quantum   Node: ba13d898c61d

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eq. (184)

For a natural number d, a d × d complex matrix S, and a proof hS that S is Hermitian, matrix_pseudo_inv_sqrt d S hS is the d × d complex matrix U * D * star U, where U = hS.eigenvectorUnitary.1 and D is the diagonal matrix with i-th entry 1 / Real.sqrt (hS.eigenvalues i) if 0 < hS.eigenvalues i and 0 otherwise.
-/

/-- The Moore-Penrose pseudoinverse square root S^{-1/2} of a Hermitian matrix. -/
noncomputable def matrix_pseudo_inv_sqrt (d : ℕ) (S : Matrix (Fin d) (Fin d) ℂ) (hS : S.IsHermitian) :
    Matrix (Fin d) (Fin d) ℂ := let U := hS.eigenvectorUnitary.1
  U * Matrix.diagonal (fun i => if 0 < hS.eigenvalues i then ((1 / Real.sqrt (hS.eigenvalues i) : ℝ) : ℂ) else 0) * star U
