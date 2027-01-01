import AFTD.Prelude

/-!
# hypermetric_frame_bound

Topic: combinatorics   Node: ad0556baa5b9

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

For a real positive semidefinite matrix K on a finite type and real weights w nonpositive outside A, the signed quadratic form of the entrywise square is at least 2r times the weighted diagonal sum minus |A|r², for every r ≥ 0.
-/

namespace HMFrame
open Matrix Finset
open scoped InnerProductSpace MatrixOrder Matrix.Norms.Operator
noncomputable section

variable {I : Type*} [Fintype I] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma project {J : Type*} [Fintype J] (v : I → E) (w : I → ℝ) (b : J → E)
    (ob : Orthonormal ℝ b) (r : ℝ) :
    2*r * (∑ i, w i * ∑ k, ⟪b k,v i⟫_ℝ ^ 2) - (Fintype.card J : ℝ)*r^2 ≤
      ∑ i, ∑ j, w i * w j * ⟪v i,v j⟫_ℝ ^ 2 := by
  classical
  let V : I ⊕ J → E := Sum.elim v b
  let u : I ⊕ J → ℝ := Sum.elim w (fun _ => -r)
  have h : 0 ≤ ∑ i, ∑ j, u i * u j * ⟪V i,V j⟫_ℝ ^ 2 := by
    have G := Matrix.posSemidef_gram ℝ V
    have hh := (G.hadamard G).dotProduct_mulVec_nonneg u
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, hadamard_apply, gram_apply,
      Finset.mul_sum] at hh
    simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using hh
  have mixed : (∑ i, ∑ k, w i * -r * ⟪v i,b k⟫_ℝ ^ 2) =
      -r * ∑ i, w i * ∑ k, ⟪b k,v i⟫_ℝ ^ 2 := by
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [real_inner_comm]
    ring
  have mixed' : (∑ k, ∑ i, -r * w i * ⟪b k,v i⟫_ℝ ^ 2) =
      -r * ∑ i, w i * ∑ k, ⟪b k,v i⟫_ℝ ^ 2 := by
    rw [sum_comm]
    simp only [Finset.mul_sum, mul_assoc]
  have self : (∑ k, ∑ l, -r * -r * ⟪b k,b l⟫_ℝ ^ 2) = (Fintype.card J : ℝ)*r^2 := by
    simp [orthonormal_iff_ite.mp ob, ite_pow, pow_two]
  simp only [Fintype.sum_sum_type, V, u, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib] at h
  rw [mixed,mixed',self] at h
  linarith only [h]

lemma bound [FiniteDimensional ℝ E] (v : I → E) (w : I → ℝ) (A : Finset I)
    (hw : ∀ i ∉ A, w i ≤ 0) (r : ℝ) (hr : 0 ≤ r) :
    2*r * (∑ i, w i * ⟪v i,v i⟫_ℝ) - (A.card : ℝ)*r^2 ≤
      ∑ i, ∑ j, w i * w j * ⟪v i,v j⟫_ℝ ^ 2 := by
  classical
  let f : ↥A → E := fun i => v i
  let L := Submodule.span ℝ (Set.range f)
  let B := stdOrthonormalBasis ℝ L
  let b := fun i => (B i : E)
  have ob : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (orthonormal_iff_ite.mp B.orthonormal) i j
  apply le_trans _ (project v w b ob r)
  apply sub_le_sub
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
    rw [real_inner_self_eq_norm_sq]
    by_cases hi : i ∈ A
    · have hiL : v i ∈ L := Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
      have eq : ∑ k, ⟪b k,v i⟫_ℝ ^ 2 = ‖v i‖^2 := B.sum_sq_inner_right ⟨_,hiL⟩
      exact le_of_eq (congrArg (w i * ·) eq.symm)
    · refine mul_le_mul_of_nonpos_left ?_ (hw i hi)
      simpa only [Real.norm_eq_abs,sq_abs] using
        (ob.sum_inner_products_le (s := univ) (v i))
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simp only [Fintype.card_fin]
    have d : Module.finrank ℝ L ≤ Fintype.card ↥A := finrank_range_le_card (R := ℝ) f
    rw [Fintype.card_coe] at d
    exact_mod_cast d

lemma restrict {K : Matrix I I ℝ} (hk : K.PosSemidef) :
    ∃ v : I → EuclideanSpace ℝ I, ∀ i j, K i j = ⟪v i,v j⟫_ℝ := by
  classical
  obtain ⟨U,hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hk.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun j => U j i), fun i j => ?_⟩
  rw [hu,Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Matrix.star_apply, mul_comm]

end
end HMFrame

theorem hypermetric_frame_bound {I : Type*} [Fintype I] (K : Matrix I I ℝ) (hk : K.PosSemidef)
    (w : I → ℝ) (A : Finset I) (hw : ∀ i ∉ A, w i ≤ 0) (r : ℝ) (hr : 0 ≤ r) :
    2*r * (∑ i, w i * K i i) - (A.card : ℝ)*r^2 ≤
      ∑ i, ∑ j, w i * w j * K i j ^ 2 := by
  obtain ⟨v,h⟩ := HMFrame.restrict hk
  simp_rw [h]
  exact HMFrame.bound v w A hw r hr
