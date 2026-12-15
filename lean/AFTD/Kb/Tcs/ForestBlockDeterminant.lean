import AFTD.Prelude
import AFTD.Kb.Tcs.ForestBlockMatrix
import AFTD.Kb.Tcs.ForestGramPolynomial

/-!
# forest_block_determinant

Topic: combinatorics   Node: 8d42de8aeb07

Provenance: helper lemma. Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. The block matrix is TᴴT. Expand the determinant by row multilinearity using the nonnegative principal minors of W TᴴT Wᴴ. Exchange the two rectangular factors inside the determinant.

For every complex m by 4 matrix W, labelling π of the four endpoints by Fin 4, and complex vector z of length m, the complex evaluation of forest_gram_polynomial W (forest_block_matrix π) at z equals det(I+T(Wᴴ diag(z) W)Tᴴ), where T has a 1 in row π i of column i and zeros elsewhere.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

noncomputable def forest_incidence (π : Fin 4 → Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun k i => if k = π i then 1 else 0

theorem forest_block_gram (π : Fin 4 → Fin 4) :
    (forest_block_matrix π).map Complex.ofRealHom =
      (forest_incidence π)ᴴ * forest_incidence π := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (π i)]
  · by_cases e : π i = π j <;> simp [forest_block_matrix,forest_incidence,e]
  · intro k _ hk
    simp [forest_incidence,hk]
  · simp

theorem forest_block_positive (π : Fin 4 → Fin 4) :
    ((forest_block_matrix π).map Complex.ofRealHom).PosSemidef := by
  rw [forest_block_gram]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem forest_det_expand {n : Type} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) (z : n → ℂ) :
    (1 + diagonal z * G).det =
      ∑ s : Finset n, (∏ i ∈ s, z i) *
        (G.submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det := by
  classical
  let D := (detRowAlternating : (n → ℂ) [⋀^n]→ₗ[ℂ] ℂ)
  rw [add_comm]
  change D ((fun i => (diagonal z * G) i) + (fun i => (1 : Matrix n n ℂ) i)) = _
  rw [D.map_add_univ]
  refine sum_congr rfl fun s _ => ?_
  have he : s.piecewise (fun i => (diagonal z * G) i) (fun i => (1 : Matrix n n ℂ) i) =
      fun i => (if i ∈ s then z i else 1) • s.piecewise G (1 : Matrix n n ℂ) i := by
    funext i j
    by_cases hi : i ∈ s <;> simp [piecewise,hi,diagonal_mul]
  rw [he,D.map_smul_univ,Finset.prod_ite_mem,Finset.univ_inter,smul_eq_mul]
  exact congrArg _ (Matrix.det_piecewise_one_eq_submatrix_det G s)

theorem forest_gram_eval {m : ℕ} (W : Matrix (Fin m) (Fin 4) ℂ)
    {X : Matrix (Fin 4) (Fin 4) ℝ} (hx : (X.map Complex.ofRealHom).PosSemidef) :
    ∀ z : Fin m → ℂ, MvPolynomial.eval₂ Complex.ofRealHom z (forest_gram_polynomial W X) =
      (1 + diagonal z * (W * X.map Complex.ofRealHom * Wᴴ)).det := by
  intro z
  let G := W * X.map Complex.ofRealHom * Wᴴ
  have hg : G.PosSemidef := hx.mul_mul_conjTranspose_same W
  rw [forest_det_expand]
  unfold forest_gram_polynomial
  dsimp only
  rw [MvPolynomial.eval₂_sum]
  refine sum_congr rfl fun s _ => ?_
  have hr := (Complex.nonneg_iff.mp (hg.submatrix (Subtype.val : s → Fin m)).det_nonneg).2
  rw [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,MvPolynomial.eval₂_prod,mul_comm]
  simp only [MvPolynomial.eval₂_X]
  congr 1
  apply Complex.ext
  · rfl
  exact hr

theorem forest_block_determinant {m : ℕ} (W : Matrix (Fin m) (Fin 4) ℂ)
    (π : Fin 4 → Fin 4) (z : Fin m → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom z (forest_gram_polynomial W (forest_block_matrix π)) =
      (1 + forest_incidence π * (Wᴴ * diagonal z * W) * (forest_incidence π)ᴴ).det := by
  rw [forest_gram_eval W (forest_block_positive π),forest_block_gram]
  let T := forest_incidence π
  have he := Matrix.det_one_add_mul_comm (diagonal z * W * Tᴴ) (T * Wᴴ)
  simpa only [T,Matrix.mul_assoc] using he
