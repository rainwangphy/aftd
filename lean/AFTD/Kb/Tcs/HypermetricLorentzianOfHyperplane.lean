import AFTD.Prelude
import AFTD.Kb.Tcs.IsPosLorentzian

/-!
# hypermetric_lorentzian_of_hyperplane

Topic: combinatorics   Node: 76a16b296ae6

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

If a symmetric real matrix is entrywise strictly positive and its quadratic form is nonpositive on the kernel of a linear functional, it is positive Lorentzian.
-/

open Matrix Finset in
theorem hypermetric_lorentzian_of_hyperplane {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (symm : P.IsHermitian) (pos : ∀ i j, 0 < P i j)
    (u : I → ℝ) (hp : ∀ x : I → ℝ, u ⬝ᵥ x = 0 → x ⬝ᵥ P *ᵥ x ≤ 0) :
    is_pos_lorentzian P := by
  refine ⟨symm,pos,fun h => Fintype.card_le_one_iff_subsingleton.mpr ⟨?_⟩⟩
  let v : I → I → ℝ := fun i => ⇑(h.eigenvectorBasis i)
  have dot (i j) : v i ⬝ᵥ v j = if i = j then (1:ℝ) else 0 := by
    have e := congrFun (h.star_eigenvectorUnitary_mulVec j) i
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,
      Pi.single_apply] at e
    exact e
  have act (i) : P *ᵥ v i = h.eigenvalues i • v i := h.mulVec_eigenvectorBasis i
  have ortho (i) (hi : 0 < h.eigenvalues i) : u ⬝ᵥ v i ≠ 0 := by
    intro e
    have t := hp _ e
    rw [act,dotProduct_smul,dot,if_pos rfl,smul_eq_mul,mul_one] at t
    exact hi.not_ge t
  have unique (i j) (hi : 0 < h.eigenvalues i) (hj : 0 < h.eigenvalues j) : i = j := by
    by_contra ne
    let a := u ⬝ᵥ v i
    let b := u ⬝ᵥ v j
    have hx : u ⬝ᵥ (b • v i - a • v j) = 0 := by
      rw [dotProduct_sub,dotProduct_smul,dotProduct_smul]
      change b*a-a*b=0
      ring
    have e := hp _ hx
    rw [mulVec_sub,mulVec_smul,mulVec_smul,act,act] at e
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,dot,
      if_true, if_neg ne,if_neg (Ne.symm ne),smul_eq_mul] at e
    have p : 0 < a^2 := sq_pos_of_ne_zero (ortho i hi)
    have q : 0 < b^2 := sq_pos_of_ne_zero (ortho j hj)
    linarith only [e,mul_pos hi q,mul_pos hj p]
  intro i j
  let e : I ≃ Fin (Fintype.card I) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have he (i : {k // 0 < h.eigenvalues₀ k}) : 0 < h.eigenvalues (e.symm i.val) := by
    change 0 < h.eigenvalues₀ (e (e.symm i.val))
    rw [e.apply_symm_apply]
    exact i.property
  exact Subtype.ext (e.symm.injective (unique _ _ (he i) (he j)))
