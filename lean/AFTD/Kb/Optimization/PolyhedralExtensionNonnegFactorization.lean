import AFTD.Prelude
import AFTD.Kb.Optimization.PolyhedralExtension
import AFTD.Kb.Optimization.HasNonnegFactorization
import AFTD.Kb.Optimization.PolyhedralExtensionUnitRepresentation
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Optimization.EconCSLibLinearAlgebraFarkasLemma
import AFTD.Kb.Tcs.C
import AFTD.Kb.Optimization.EconCSLibLinearAlgebraIsFeasible
import AFTD.Kb.Optimization.EconCSLibLinearAlgebraRowEval

/-!
# polyhedral_extension_nonneg_factorization

Topic: integer_programming   Node: 46865006e00e

Provenance: helper lemma. arXiv:2612.14834 Lemma 2.1

Let P = conv{v_j : j ∈ J} in ℝ^m be the convex hull of finitely many points with at least two distinct, and let h_i for i ∈ I be affine functions with h_i(v_j) ≥ 0 for all i and j. Then for every polyhedral extension of P of size r, the slack matrix S_ij = h_i(v_j) has a nonnegative factorization of size r.
-/

private theorem polyhedral_extension_nonneg_factorization_aux
    {d r : ℕ} (L : AffineSubspace ℝ (Fin d → ℝ))
    (g : Fin r → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (y0 : Fin d → ℝ) (hy0 : y0 ∈ L) (hfeas : ∀ k, 0 ≤ g k y0)
    (hf : ∀ y ∈ L, (∀ k, 0 ≤ g k y) → 0 ≤ f y) (hf0 : f y0 = 0) :
    ∃ lam : Fin r → ℝ, (∀ k, 0 ≤ lam k) ∧ ∀ y ∈ L, f y = ∑ k, lam k * g k y := by
  classical
  let B := Module.finBasis ℝ L.direction
  let A : Fin r → Fin (Module.finrank ℝ L.direction) → ℝ :=
    fun k i => (g k).linear (B i : Fin d → ℝ)
  let c : Fin (Module.finrank ℝ L.direction) → ℝ := fun i => f.linear (B i : Fin d → ℝ)
  let bvec : Fin r → ℝ := fun k => - g k y0
  have hbound : ∀ x : Fin (Module.finrank ℝ L.direction) → ℝ,
      (∀ k, bvec k ≤ ∑ i, A k i * x i) → (- f y0) ≤ ∑ i, c i * x i := by
    intro x hx
    set v : Fin d → ℝ := (B.equivFun.symm x : Fin d → ℝ) with hv_def
    have vmem : v ∈ L.direction := (B.equivFun.symm x).2
    have vv : v = ∑ i, x i • (B i : Fin d → ℝ) := by
      rw [hv_def, Module.Basis.equivFun_symm_apply]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    set y : Fin d → ℝ := v +ᵥ y0 with hy_def
    have hymem : y ∈ L := AffineSubspace.vadd_mem_of_mem_direction vmem hy0
    have hgy : ∀ k, g k y = g k y0 + ∑ i, A k i * x i := by
      intro k
      have h1 : g k y = (g k).linear v + g k y0 := by
        rw [hy_def]; simpa using AffineMap.map_vadd (g k) y0 v
      rw [h1]
      have h2 : (g k).linear v = ∑ i, A k i * x i := by
        rw [vv, map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul]; simp only [A, smul_eq_mul]; ring
      rw [h2]; ring
    have hfpos : 0 ≤ f y := hf y hymem (fun k => by rw [hgy k]; linarith [hx k])
    have hfy : f y = f y0 + ∑ i, c i * x i := by
      have h1 : f y = f.linear v + f y0 := by
        rw [hy_def]; simpa using AffineMap.map_vadd f y0 v
      rw [h1]
      have h2 : f.linear v = ∑ i, c i * x i := by
        rw [vv, map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul]; simp only [c, smul_eq_mul]; ring
      rw [h2]; ring
    rw [hfy] at hfpos
    linarith
  have hS : EconCSLib.LinearAlgebra.IsFeasible A bvec := by
    refine ⟨fun _ => 0, ?_⟩
    intro k
    simp only [EconCSLib.LinearAlgebra.rowEval, mul_zero, Finset.sum_const_zero]
    simp only [bvec]; linarith [hfeas k]
  obtain ⟨lam, hlam_nn, hlam_col, hlam_bound⟩ :=
    (EconCSLib.LinearAlgebra.farkas_lemma A bvec c (- f y0) hS).mp hbound
  refine ⟨lam, hlam_nn, ?_⟩
  intro y hymem
  have hvmem : y - y0 ∈ L.direction :=
    (AffineSubspace.vsub_right_mem_direction_iff_mem hy0 y).mpr hymem
  let t : Fin (Module.finrank ℝ L.direction) → ℝ := B.equivFun ⟨y - y0, hvmem⟩
  have hdec : y - y0 = ∑ i, t i • (B i : Fin d → ℝ) := by
    have h2 : ((B.equivFun.symm t : L.direction) : Fin d → ℝ)
        = ∑ i, t i • (B i : Fin d → ℝ) := by
      rw [Module.Basis.equivFun_symm_apply]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    have hsym : B.equivFun.symm t = ⟨y - y0, hvmem⟩ := by
      show B.equivFun.symm (B.equivFun ⟨y - y0, hvmem⟩) = _
      exact B.equivFun.symm_apply_apply ⟨y - y0, hvmem⟩
    rw [hsym] at h2
    simpa using h2
  have hy_eq : y = (y - y0) +ᵥ y0 := by show y = (y - y0) + y0; abel
  have hgy : ∀ k, g k y = g k y0 + ∑ i, t i * A k i := by
    intro k
    have h1 : g k y = (g k).linear (y - y0) + g k y0 := by
      rw [hy_eq]; simpa using AffineMap.map_vadd (g k) y0 (y - y0)
    rw [h1]
    have h2 : (g k).linear (y - y0) = ∑ i, t i * A k i := by
      rw [hdec, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul]; simp only [A, smul_eq_mul]
    rw [h2]; ring
  have hfy : f y = f y0 + ∑ i, t i * c i := by
    have h1 : f y = f.linear (y - y0) + f y0 := by
      rw [hy_eq]; simpa using AffineMap.map_vadd f y0 (y - y0)
    rw [h1]
    have h2 : f.linear (y - y0) = ∑ i, t i * c i := by
      rw [hdec, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul]; simp only [c, smul_eq_mul]
    rw [h2]; ring
  have hS0 : ∑ k, lam k * g k y0 = 0 := by
    have hb' : 0 ≤ ∑ k, lam k * (- g k y0) := by
      have h0 : -f y0 = 0 := by rw [hf0]; ring
      rw [h0] at hlam_bound
      simpa only [bvec] using hlam_bound
    have hsum_eq : ∑ k, lam k * (- g k y0) = - ∑ k, lam k * g k y0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsum_eq] at hb'
    have hnn : 0 ≤ ∑ k, lam k * g k y0 :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (hlam_nn k) (hfeas k))
    linarith
  have step1 : ∑ k, lam k * g k y
      = ∑ k, lam k * g k y0 + ∑ k, lam k * (∑ i, t i * A k i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => by rw [hgy k, mul_add])
  have step2 : ∑ k, lam k * (∑ i, t i * A k i) = ∑ i, t i * c i := by
    have h1 : ∑ k, lam k * (∑ i, t i * A k i) = ∑ k, ∑ i, lam k * (t i * A k i) := by
      refine Finset.sum_congr rfl (fun k _ => ?_); rw [Finset.mul_sum]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h2 : ∑ k, lam k * (t i * A k i) = t i * ∑ k, lam k * A k i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [h2, hlam_col i]
  have key : ∑ k, lam k * g k y = f y := by
    calc ∑ k, lam k * g k y
        = ∑ k, lam k * g k y0 + ∑ k, lam k * (∑ i, t i * A k i) := step1
      _ = 0 + ∑ i, t i * c i := by rw [hS0, step2]
      _ = f y := by rw [hfy, hf0]
  exact key.symm

/-- Every polyhedral extension of size r gives a nonnegative factorization of size r for any valid slack matrix. -/
theorem polyhedral_extension_nonneg_factorization
    {m : ℕ} {I J : Type*} [Finite J]
    (v : J → Fin m → ℝ)
    (h_distinct : ∃ j₁ j₂ : J, v j₁ ≠ v j₂)
    (h : I → (Fin m → ℝ) →ᵃ[ℝ] ℝ)
    (h_valid : ∀ i j, 0 ≤ h i (v j))
    {r : ℕ} (ext : PolyhedralExtension (convexHull ℝ (Set.range v)) r) :
    HasNonnegFactorization (Matrix.of fun i j => h i (v j)) r := by
  classical
  cases nonempty_fintype J
  obtain ⟨κ, hκ_nonneg, hκ_sum⟩ := polyhedral_extension_unit_representation v h_distinct ext
  obtain ⟨j₁, j₂, -⟩ := h_distinct
  let S : Set (Fin ext.d → ℝ) :=
    {y | y ∈ (ext.L : Set (Fin ext.d → ℝ)) ∧ ∀ k, 0 ≤ ext.g k y}
  have hproj : ext.π '' S = convexHull ℝ (Set.range v) := ext.proj_eq
  have hy : ∀ j : J, ∃ y, y ∈ (ext.L : Set (Fin ext.d → ℝ)) ∧ (∀ k, 0 ≤ ext.g k y) ∧ ext.π y = v j := by
    intro j
    have hj : v j ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ (Set.mem_range_self j)
    rw [← hproj] at hj
    obtain ⟨y, hyS, hyπ⟩ := hj
    exact ⟨y, hyS.1, hyS.2, hyπ⟩
  choose y hyL hyg hyπ using hy
  have hmem_P : ∀ y ∈ S, ext.π y ∈ convexHull ℝ (Set.range v) := fun y hy =>
    hproj.le (Set.mem_image_of_mem ext.π hy)
  have h_row : ∀ i : I, ∃ (a : Fin r → ℝ), (∀ k, 0 ≤ a k) ∧
      ∀ y' ∈ (ext.L : Set (Fin ext.d → ℝ)), h i (ext.π y') = ∑ k, a k * ext.g k y' := by
    intro i
    let s : Finset ℝ := Finset.univ.image (fun j => h i (v j))
    have hs : s.Nonempty := ⟨h i (v j₁), Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩⟩
    let c : ℝ := s.min' hs
    obtain ⟨j0, -, hj0⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
    have hc_nonneg : 0 ≤ c := by
      change 0 ≤ s.min' hs
      rw [← hj0]
      exact h_valid i j0
    have hc_le : ∀ j, c ≤ h i (v j) := fun j =>
      Finset.min'_le s (h i (v j)) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have hP_lower : ∀ x ∈ convexHull ℝ (Set.range v), c ≤ h i x := by
      intro x hx
      apply convexHull_min _ ((convex_Ici c).affine_preimage (h i)) hx
      rintro _ ⟨j, rfl⟩
      exact hc_le j
    let f : (Fin ext.d → ℝ) →ᵃ[ℝ] ℝ := (h i).comp ext.π - AffineMap.const ℝ (Fin ext.d → ℝ) c
    have hf_eval : ∀ y', f y' = h i (ext.π y') - c := fun y' => rfl
    have hf_nonneg : ∀ y' ∈ (ext.L : Set (Fin ext.d → ℝ)), (∀ k, 0 ≤ ext.g k y') → 0 ≤ f y' := by
      intro y' hy'L hy'g
      have hy'S : y' ∈ S := ⟨hy'L, hy'g⟩
      have := hP_lower (ext.π y') (hmem_P y' hy'S)
      rw [hf_eval]
      linarith
    have hf_zero : f (y j0) = 0 := by
      have hj0_c : h i (v j0) = c := hj0
      rw [hf_eval, hyπ j0, hj0_c, sub_self]
    obtain ⟨lam, hlam_nonneg, hlam_sum⟩ :=
      polyhedral_extension_nonneg_factorization_aux ext.L ext.g f (y j0) (hyL j0) (hyg j0) hf_nonneg hf_zero
    refine ⟨fun k => lam k + c * κ k, ?_, ?_⟩
    · intro k
      exact add_nonneg (hlam_nonneg k) (mul_nonneg hc_nonneg (hκ_nonneg k))
    · intro y' hy'L
      have h1 := hlam_sum y' hy'L
      have h2 := hκ_sum y' hy'L
      rw [hf_eval] at h1
      calc h i (ext.π y') = (h i (ext.π y') - c) + c * 1 := by ring
      _ = (∑ k, lam k * ext.g k y') + c * (∑ k, κ k * ext.g k y') := by rw [h1, h2]
      _ = ∑ k, (lam k + c * κ k) * ext.g k y' := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)
  choose A hA_nonneg hA_sum using h_row
  let B : Matrix (Fin r) J ℝ := Matrix.of (fun k j => ext.g k (y j))
  refine ⟨Matrix.of A, B, ?_, ?_, ?_⟩
  · intro i k
    exact hA_nonneg i k
  · intro k j
    exact hyg j k
  · ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    have := hA_sum i (y j) (hyL j)
    rw [hyπ j] at this
    rw [this]
    rfl
