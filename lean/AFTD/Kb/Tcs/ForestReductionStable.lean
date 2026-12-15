import AFTD.Prelude
import AFTD.Kb.Tcs.ForestDisjointReduction
import AFTD.Kb.Tcs.ForestBlockDeterminant
import AFTD.Kb.Tcs.ForestRealStable
import AFTD.Kb.Tcs.ForestBlockMatrix
import AFTD.Kb.Tcs.ForestEdgePolynomial
import AFTD.Kb.Tcs.ForestGramPolynomial
import AFTD.Kb.Tcs.M

/-!
# forest_reduction_stable

Topic: combinatorics   Node: 6b131c08f458

Provenance: helper lemma. Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. The Gram matrix has rank at most four and nonnegative principal minors. A kernel vector v for I+diag(z)G with all imaginary parts positive would make the imaginary part of the inner product of Gv with v strictly negative. Apply condition (II).

Under forest_disjoint_reduction W Ψ, for every real 4 by 4 matrix X whose complexification is positive semidefinite, Ψ applied to forest_gram_polynomial W X is real stable.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

theorem forest_det_nonzero {n : Type} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hg : G.PosSemidef) {z : n → ℂ} (hz : ∀ i, 0 < (z i).im) :
    (1 + diagonal z * G).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [Matrix.add_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec] at h
  let w := G *ᵥ v
  have he (i : n) : v i = -(z i * w i) := by
    have h1 := congrFun h i
    rw [Pi.add_apply,Matrix.mulVec_diagonal,Pi.zero_apply] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hw : ∃ i, w i ≠ 0 := by
    by_contra! hc
    exact hv (funext fun i => by simp [he i,hc])
  have him : (star w ⬝ᵥ v).im = 0 := by
    rw [Matrix.star_dotProduct]
    have hr := (Complex.nonneg_iff.mp (hg.dotProduct_mulVec_nonneg v)).2
    simp [w,← hr]
  have him' (i : n) : (star w i * v i).im = -((z i).im * Complex.normSq (w i)) := by
    rw [he,Pi.star_apply,mul_neg,mul_left_comm,Complex.star_def,mul_comm ((starRingEnd ℂ) _),Complex.mul_conj]
    simp
  have hh : (star w ⬝ᵥ v).im < 0 := by
    rw [dotProduct,Complex.im_sum]
    simp_rw [him']
    apply Finset.sum_neg'
    · exact fun i _ => neg_nonpos.mpr (mul_nonneg (hz i).le (Complex.normSq_nonneg _))
    obtain ⟨i,hi⟩ := hw
    exact ⟨i,mem_univ _,neg_lt_zero.mpr (mul_pos (hz i) (Complex.normSq_pos.mpr hi))⟩
  exact hh.ne him

theorem forest_gram_stable {m : ℕ} (W : Matrix (Fin m) (Fin 4) ℂ)
    {X : Matrix (Fin 4) (Fin 4) ℝ} (hx : (X.map Complex.ofRealHom).PosSemidef) :
    forest_real_stable (forest_gram_polynomial W X) := by
  right
  intro z hz
  rw [forest_gram_eval W hx]
  exact forest_det_nonzero (hx.mul_mul_conjTranspose_same W) hz

theorem forest_gram_support {m : ℕ} (W : Matrix (Fin m) (Fin 4) ℂ)
    {X : Matrix (Fin 4) (Fin 4) ℝ} (hx : (X.map Complex.ofRealHom).PosSemidef) :
    let p := forest_gram_polynomial W X
    (∀ i, p.degreeOf i ≤ 1) ∧ (∀ d, 0 ≤ p.coeff d) ∧ p.totalDegree ≤ 4 := by
  classical
  let G := W * X.map Complex.ofRealHom * Wᴴ
  have hg : G.PosSemidef := hx.mul_mul_conjTranspose_same W
  unfold forest_gram_polynomial
  dsimp only
  refine ⟨fun i => ?_,fun d => ?_,?_⟩
  · apply le_trans (MvPolynomial.degreeOf_sum_le _ _ _)
    apply Finset.sup_le
    intro s _
    apply le_trans (MvPolynomial.degreeOf_mul_le _ _ _)
    rw [MvPolynomial.degreeOf_C,zero_add]
    apply le_trans (MvPolynomial.degreeOf_prod_le _ _ _)
    simp [MvPolynomial.degreeOf_X]
    split <;> simp
  · rw [MvPolynomial.coeff_sum]
    apply Finset.sum_nonneg
    intro s _
    rw [MvPolynomial.coeff_C_mul]
    apply mul_nonneg (Complex.nonneg_iff.mp
        (hg.submatrix (Subtype.val : s → Fin m)).det_nonneg).1
    have h := MvPolynomial.coeff_prod_X_pow (R := ℝ) d (fun _ => 1) s
    simp only [pow_one] at h
    rw [h]
    split <;> simp
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro s _
    let M := G.submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)
    by_cases he : M.det = 0
    · change (MvPolynomial.C M.det.re * ∏ i ∈ s, MvPolynomial.X i).totalDegree ≤ 4
      simp [he]
    have hr : Fintype.card s ≤ Fintype.card (Fin 4) := by
      rw [← M.rank_of_isUnit ((M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr he))]
      exact le_trans (Matrix.rank_submatrix_le G _ _)
        (le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_le_card_width _))
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    rw [MvPolynomial.totalDegree_C,zero_add]
    apply le_trans (MvPolynomial.totalDegree_finsetProd _ _)
    simpa using hr

theorem forest_reduction_stable {m : ℕ} {W : Matrix (Fin m) (Fin 4) ℂ}
    {Ψ : MvPolynomial (Fin m) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ}
    (h : forest_disjoint_reduction W Ψ)
    {X : Matrix (Fin 4) (Fin 4) ℝ} (hx : (X.map Complex.ofRealHom).PosSemidef) :
    forest_real_stable (Ψ (forest_gram_polynomial W X)) := by
  obtain ⟨h1,h2,h3⟩ := forest_gram_support W hx
  exact h.2.2 _ h1 h2 h3 (forest_gram_stable W hx)
