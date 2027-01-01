import AFTD.Prelude
import AFTD.Kb.Tcs.TournamentSkewMatrix
import AFTD.Kb.Tcs.SahooTournamentMatrix
import AFTD.Kb.Tcs.RegularTournamentSkewMatrixMulVecOneEqZero
import AFTD.Kb.Tcs.TournamentHermitianMatrixEqAllOnesSubOneAddISmulSkew
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# regular_tournament_hermitian_charpoly

Topic: graphs   Node: 043f92ee4316

Provenance: formalization of a published result. Source: arXiv:2612.48747, Theorem 5.1 (Hermitian Spectra and Determinants of Tournaments)

For any natural number k, let T be a tournament of type Digraph (Fin (2 * k + 1)) satisfying digraph_is_tournament T such that every vertex has out-degree k (for all i, (Finset.univ.filter (fun j => T.Adj i j)).card = k). Then in the polynomial ring ℂ[X], (Polynomial.X + 1) * (sahoo_tournament_matrix T).charpoly = (Polynomial.X + 1 - (2 * k + 1 : ℂ[X])) * ((Matrix.scalar (Fin (2 * k + 1)) (Polynomial.X + 1)) - (Complex.I • tournament_skew_matrix T).map Polynomial.C).det.
-/

open scoped Classical Matrix Polynomial

def regular_tournament_hermitian_charpoly_shear_matrix {R : Type*} [CommRing R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => if i = 0 ∨ i = j then 1 else 0

theorem regular_tournament_hermitian_charpoly_shear_matrix_isUpperTriangular
    {R : Type*} [CommRing R] (n : ℕ) :
    (regular_tournament_hermitian_charpoly_shear_matrix (R := R) n).IsUpperTriangular := by
  intro i j hij
  dsimp [regular_tournament_hermitian_charpoly_shear_matrix]
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact Nat.not_lt_zero j.val hij
  have hne : ¬(i = 0 ∨ i = j) := by
    intro h
    cases h with
    | inl h => exact hi0 h
    | inr h => exact ne_of_gt hij h
  rw [if_neg hne]

theorem regular_tournament_hermitian_charpoly_shear_matrix_diag
    {R : Type*} [CommRing R] (n : ℕ) (i : Fin (n + 1)) :
    regular_tournament_hermitian_charpoly_shear_matrix (R := R) n i i = 1 := by
  dsimp [regular_tournament_hermitian_charpoly_shear_matrix]
  rw [if_pos (Or.inr rfl)]

theorem regular_tournament_hermitian_charpoly_shear_matrix_det
    {R : Type*} [CommRing R] (n : ℕ) :
    (regular_tournament_hermitian_charpoly_shear_matrix (R := R) n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular
    (regular_tournament_hermitian_charpoly_shear_matrix_isUpperTriangular n)]
  simp [regular_tournament_hermitian_charpoly_shear_matrix_diag]

theorem regular_tournament_hermitian_charpoly_updateCol_zero_mul_shear
    {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    let B := A - Matrix.of (fun _ _ => (1 : R))
    (B.updateCol 0 (fun _ => 1)) * regular_tournament_hermitian_charpoly_shear_matrix n =
      A.updateCol 0 (fun _ => 1) := by
  intro B
  ext r c
  rw [Matrix.mul_apply]
  dsimp [regular_tournament_hermitian_charpoly_shear_matrix]
  by_cases hc : c = 0
  · rw [hc]
    have hterm : ∀ k : Fin (n + 1),
        (B.updateCol 0 (fun _ => 1) r k * (if k = 0 ∨ k = 0 then 1 else 0 : R)) =
          if k = 0 then 1 else 0 := by
      intro k
      by_cases hk : k = 0
      · simp [hk, Matrix.updateCol_self]
      · simp [hk, Matrix.updateCol_ne]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ 0)]
    simp [Matrix.updateCol_self]
  · have h0c : (0 : Fin (n + 1)) ≠ c := Ne.symm hc
    have hterm : ∀ k : Fin (n + 1),
        (B.updateCol 0 (fun _ => 1) r k * (if k = 0 ∨ k = c then 1 else 0 : R)) =
          (if k = 0 then 1 else 0) + (if k = c then A r c - 1 else 0) := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0
        simp [h0c, Matrix.updateCol_self]
      · by_cases hkc : k = c
        · subst hkc
          simp [hk0, B]
        · simp [hk0, hkc]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', Finset.mem_univ, Matrix.updateCol_ne hc]

theorem regular_tournament_hermitian_charpoly_det_updateCol_zero_eq
    {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (A.updateCol 0 (fun _ => 1)).det =
      ((A - Matrix.of (fun _ _ => (1 : R))).updateCol 0 (fun _ => 1)).det := by
  have h := congr_arg Matrix.det (regular_tournament_hermitian_charpoly_updateCol_zero_mul_shear A)
  rw [Matrix.det_mul, regular_tournament_hermitian_charpoly_shear_matrix_det, mul_one] at h
  exact h.symm

theorem regular_tournament_hermitian_charpoly_det_eq_smul_det_updateCol_one
    {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (s : R)
    (hs : ∀ k, ∑ i, A k i = s) :
    A.det = s * (A.updateCol 0 (fun _ => 1)).det := by
  have h := Matrix.det_updateCol_sum A 0 (fun _ => 1)
  have h_col : (fun k => ∑ i, (1 : R) • A k i) = (fun _ => s) := by
    ext k
    simp only [one_smul]
    exact hs k
  have h_smul : (fun _ : Fin (n + 1) => s) = s • (fun _ => (1 : R)) := by
    ext k
    simp
  rw [h_col, h_smul, Matrix.det_updateCol_smul] at h
  simp only [one_smul] at h
  exact h.symm

theorem regular_tournament_hermitian_charpoly_row_sum_sub_all_ones
    {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (s : R)
    (hs : ∀ k, ∑ i, A k i = s) (k : Fin (n + 1)) :
    ∑ i, (A - Matrix.of (fun _ _ => (1 : R)) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) k i =
      s - ((n + 1 : ℕ) : R) := by
  simp only [Matrix.sub_apply, Matrix.of_apply]
  rw [Finset.sum_sub_distrib, hs k]
  simp

theorem regular_tournament_hermitian_charpoly_matrix_det_sub_all_ones_of_row_sum_eq
    {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (s : R)
    (hs : ∀ k, ∑ i, A k i = s) :
    s * (A - Matrix.of (fun _ _ => (1 : R))).det = (s - ((n + 1 : ℕ) : R)) * A.det := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := A - Matrix.of (fun _ _ => 1)
  have hA := regular_tournament_hermitian_charpoly_det_eq_smul_det_updateCol_one A s hs
  have hB := regular_tournament_hermitian_charpoly_det_eq_smul_det_updateCol_one B
    (s - ((n + 1 : ℕ) : R)) (regular_tournament_hermitian_charpoly_row_sum_sub_all_ones A s hs)
  have heq := regular_tournament_hermitian_charpoly_det_updateCol_zero_eq A
  calc
    s * B.det = s * ((s - ((n + 1 : ℕ) : R)) * (B.updateCol 0 (fun _ => 1)).det) := by rw [hB]
    _ = (s - ((n + 1 : ℕ) : R)) * (s * (A.updateCol 0 (fun _ => 1)).det) := by
      rw [← heq]; ring
    _ = (s - ((n + 1 : ℕ) : R)) * A.det := by rw [← hA]

theorem regular_tournament_hermitian_charpoly_sahoo_tournament_matrix_charmatrix_eq
    {k : ℕ} (T : Digraph (Fin (2 * k + 1))) :
    (sahoo_tournament_matrix T).charmatrix =
      (Matrix.scalar (Fin (2 * k + 1)) (Polynomial.X + 1) -
        (Complex.I • tournament_skew_matrix T).map Polynomial.C) -
      Matrix.of (fun _ _ => (1 : ℂ[X])) := by
  ext i j
  rw [Matrix.charmatrix, tournament_hermitian_matrix_eq_all_ones_sub_one_add_i_smul_skew]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply,
    map_sub, map_add, map_one]
  split_ifs <;> ring

theorem regular_tournament_hermitian_charpoly_row_sum {k : ℕ} (T : Digraph (Fin (2 * k + 1)))
    (hT : digraph_is_tournament T)
    (hreg : ∀ i : Fin (2 * k + 1), (Finset.univ.filter (fun j => T.Adj i j)).card = k)
    (i : Fin (2 * k + 1)) :
    ∑ j : Fin (2 * k + 1), (((Matrix.scalar (Fin (2 * k + 1)) (Polynomial.X + 1)) -
      (Complex.I • tournament_skew_matrix T).map Polynomial.C) :
        Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ[X]) i j = Polynomial.X + 1 := by
  have hskew : ∑ j : Fin (2 * k + 1), tournament_skew_matrix T i j = 0 := by
    have h := regular_tournament_skew_matrix_mul_vec_one_eq_zero T hT hreg
    have hi := congr_fun h i
    rw [Matrix.mulVec_apply] at hi
    have h1 : (fun _ : Fin (2 * k + 1) => (1 : ℂ)) = 1 := rfl
    rw [h1, dotProduct_one] at hi
    exact hi
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ x : Fin (2 * k + 1), Polynomial.C (Complex.I * tournament_skew_matrix T i x)) = 0 := by
    rw [← map_sum, ← Finset.mul_sum, hskew, mul_zero, map_zero]
  rw [h2, sub_zero]

open scoped Classical Matrix Polynomial in
/-- Hermitian characteristic polynomial identity for regular tournaments of odd order. -/
theorem regular_tournament_hermitian_charpoly {k : ℕ} (T : Digraph (Fin (2 * k + 1)))
    (hT : digraph_is_tournament T)
    (hreg : ∀ i : Fin (2 * k + 1), (Finset.univ.filter (fun j => T.Adj i j)).card = k) :
    (Polynomial.X + 1) * (sahoo_tournament_matrix T).charpoly =
      (Polynomial.X + 1 - (2 * k + 1 : ℂ[X])) *
        ((Matrix.scalar (Fin (2 * k + 1)) (Polynomial.X + 1)) -
          (Complex.I • tournament_skew_matrix T).map Polynomial.C).det := by
  rw [Matrix.charpoly, regular_tournament_hermitian_charpoly_sahoo_tournament_matrix_charmatrix_eq T]
  have h := regular_tournament_hermitian_charpoly_matrix_det_sub_all_ones_of_row_sum_eq
    (A := (Matrix.scalar (Fin (2 * k + 1)) (Polynomial.X + 1) -
        (Complex.I • tournament_skew_matrix T).map Polynomial.C))
    (s := Polynomial.X + 1)
    (regular_tournament_hermitian_charpoly_row_sum T hT hreg)
  have hcast : ((2 * k + 1 : ℕ) : ℂ[X]) = (2 * k + 1 : ℂ[X]) := by push_cast; ring
  rw [hcast] at h
  exact h
