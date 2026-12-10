import AFTD.Prelude

/-!
# symmetric_matrix_factorization_of_isUnit_two_of_sum_sq_neg_one

Topic: information   Node: c1913545febd

Provenance: helper lemma. arXiv:2612.11326 Proposition 3.2

Let R be a commutative ring in which 2 is a unit and -1 is a sum of two squares. Then for every symmetric n × n matrix A over R, there exists a natural number m and an n × m matrix B over R such that B * Bᵀ = A.
-/

lemma symmetric_matrix_factorization_of_isUnit_two_of_sum_sq_neg_one_fromCols_mul_transpose
    {n : Type*} [Fintype n] {R : Type*} [CommRing R]
    (X Y₁ Y₂ : Matrix n n R) :
    Matrix.fromCols X (Matrix.fromCols Y₁ Y₂) * (Matrix.fromCols X (Matrix.fromCols Y₁ Y₂)).transpose =
      X * X.transpose + (Y₁ * Y₁.transpose + Y₂ * Y₂.transpose) := by
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]

lemma symmetric_matrix_factorization_of_isUnit_two_of_sum_sq_neg_one_sum_sq_neg_one
    {n : Type*} [Fintype n] {R : Type*} [CommRing R]
    (a b : R) (hab : a ^ 2 + b ^ 2 = -1) (Y : Matrix n n R) (hY : Y.transpose = Y) :
    (a • Y) * (a • Y).transpose + (b • Y) * (b • Y).transpose = - (Y * Y) := by
  simp_rw [Matrix.transpose_smul, hY]
  rw [smul_mul_smul_comm a Y a Y, smul_mul_smul_comm b Y b Y]
  rw [← add_smul]
  have : a * a + b * b = -1 := by
    rw [← sq, ← sq]
    exact hab
  rw [this, neg_one_smul]

lemma symmetric_matrix_factorization_of_isUnit_two_of_sum_sq_neg_one_sub_sq
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (c : R) (hc : 2 * c = 1) (A : Matrix n n R) :
    (c • (A + 1)) * (c • (A + 1)) - (c • (A - 1)) * (c • (A - 1)) = A := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm]
  rw [← smul_sub]
  have h1 : (A + 1) * (A + 1) - (A - 1) * (A - 1) = 4 • A := by noncomm_ring
  rw [h1, ← Nat.cast_smul_eq_nsmul R 4 A, smul_smul]
  have h2 : (c * c * (4 : ℕ) : R) = 1 := by
    push_cast
    calc (c * c) * 4 = (2 * c) * (2 * c) := by ring
    _ = 1 * 1 := by rw [hc]
    _ = 1 := by ring
  rw [h2, one_smul]

lemma symmetric_matrix_factorization_of_isUnit_two_of_sum_sq_neg_one_submatrix_mul_transpose
    {n : Type*} [Fintype n] {K : Type*} [Fintype K]
    {R : Type*} [CommRing R] (M : Matrix n K R) (e : Fin (Fintype.card K) ≃ K) :
    (M.submatrix id e) * (M.submatrix id e).transpose = M * M.transpose := by
  rw [Matrix.transpose_submatrix]
  rw [← Matrix.submatrix_mul (e₂ := e) (e₁ := id) (e₃ := id) _ _ e.bijective]
  rfl

/-- Every symmetric matrix over a commutative ring with 2 invertible and -1 a sum of two squares has a factorization B * Bᵀ for some n × m matrix B. -/
theorem symmetric_matrix_factorization_of_isUnit_two_of_sum_sq_neg_one
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (h2 : IsUnit (2 : R)) (hsq : ∃ a b : R, a ^ 2 + b ^ 2 = -1)
    (A : Matrix n n R) (hA : Matrix.transpose A = A) :
    ∃ (m : ℕ) (B : Matrix n (Fin m) R), B * Matrix.transpose B = A := by
  rcases h2 with ⟨u, hu⟩
  let c : R := ↑u⁻¹
  have hc : 2 * c = 1 := by
    rw [← hu]
    exact Units.mul_inv u
  rcases hsq with ⟨a, b, hab⟩
  let X : Matrix n n R := c • (A + 1)
  let Y : Matrix n n R := c • (A - 1)
  have hX : X.transpose = X := by
    rw [Matrix.transpose_smul, Matrix.transpose_add, hA, Matrix.transpose_one]
  have hY : Y.transpose = Y := by
    rw [Matrix.transpose_smul, Matrix.transpose_sub, hA, Matrix.transpose_one]
  let M : Matrix n (n ⊕ (n ⊕ n)) R := Matrix.fromCols X (Matrix.fromCols (a • Y) (b • Y))
  have hM : M * M.transpose = A := by
    rw [symmetric_matrix_factorization_of_isUnit_two_of_sum_sq_neg_one_fromCols_mul_transpose]
    rw [hX]
    rw [symmetric_matrix_factorization_of_isUnit_two_of_sum_sq_neg_one_sum_sq_neg_one a b hab Y hY]
    rw [← sub_eq_add_neg]
    exact symmetric_matrix_factorization_of_isUnit_two_of_sum_sq_neg_one_sub_sq c hc A
  let m := Fintype.card (n ⊕ (n ⊕ n))
  let e := (Fintype.equivFin (n ⊕ (n ⊕ n))).symm
  let B : Matrix n (Fin m) R := M.submatrix id e
  use m, B
  rw [symmetric_matrix_factorization_of_isUnit_two_of_sum_sq_neg_one_submatrix_mul_transpose M e]
  exact hM
