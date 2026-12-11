import AFTD.Prelude
import AFTD.Kb.Optimization.PolyhedralExtension
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Optimization.EconCSLibLinearAlgebraFarkasLemma
import AFTD.Kb.Tcs.C
import AFTD.Kb.Optimization.EconCSLibLinearAlgebraIsFeasible
import AFTD.Kb.Optimization.EconCSLibLinearAlgebraRowEval

/-!
# polyhedral_extension_unit_representation

Topic: integer_programming   Node: 68dcdcc633cc

Provenance: helper lemma. arXiv:2612.14834 Lemma 2.1

For any polytope P = conv{v_j : j ∈ J} in ℝ^m with at least two distinct points and any polyhedral extension of P with defining affine functions g on affine subspace L, the constant function 1 on L is a nonnegative linear combination of the defining affine functions.
-/

open scoped BigOperators in
set_option maxHeartbeats 800000 in
/-- Affine Farkas lemma: a nonnegative affine function on the feasible set that vanishes
at a feasible point is a nonnegative combination of the defining affine functions. -/
private lemma polyhedral_extension_unit_representation_aux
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

/-- The constant function 1 is a nonnegative combination of the defining inequalities of an extension of a non-singleton polytope. -/
lemma polyhedral_extension_unit_representation
    {m : ℕ} {J : Type*} [Finite J]
    (v : J → Fin m → ℝ)
    (h_distinct : ∃ j₁ j₂ : J, v j₁ ≠ v j₂)
    {r : ℕ} (ext : PolyhedralExtension (convexHull ℝ (Set.range v)) r) :
    ∃ (κ : Fin r → ℝ), (∀ k, 0 ≤ κ k) ∧
      ∀ y ∈ (ext.L : Set (Fin ext.d → ℝ)), 1 = ∑ k, κ k * ext.g k y := by
  classical
  letI : Fintype J := Fintype.ofFinite J
  obtain ⟨j₁, j₂, hv⟩ := h_distinct
  have hcoord : ∃ i : Fin m, v j₁ i ≠ v j₂ i := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hcoord
  let w : (Fin m → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let s : Finset ℝ := Finset.univ.image (fun j => w (v j))
  have hs : s.Nonempty := ⟨w (v j₁), Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩⟩
  let mn : ℝ := s.min' hs
  let mx : ℝ := s.max' hs
  have hmn_le : ∀ j, mn ≤ w (v j) := fun j =>
    Finset.min'_le s (w (v j)) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hle_mx : ∀ j, w (v j) ≤ mx := fun j =>
    Finset.le_max' s (w (v j)) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hw : w (v j₁) ≠ w (v j₂) := by simpa [w] using hi
  have hΔpos : 0 < mx - mn := by
    rcases lt_or_gt_of_ne hw with h | h
    · have a := hmn_le j₁; have b := hle_mx j₂; linarith
    · have a := hmn_le j₂; have b := hle_mx j₁; linarith
  have hconv_lower : Convex ℝ {x : Fin m → ℝ | mn ≤ w x} :=
    (convex_Ici mn).linear_preimage w
  have hconv_upper : Convex ℝ {x : Fin m → ℝ | w x ≤ mx} :=
    (convex_Iic mx).linear_preimage w
  have hP_lower : ∀ x ∈ convexHull ℝ (Set.range v), mn ≤ w x := fun x hx =>
    convexHull_min (fun x hx => by obtain ⟨j, rfl⟩ := hx; exact hmn_le j) hconv_lower hx
  have hP_upper : ∀ x ∈ convexHull ℝ (Set.range v), w x ≤ mx := fun x hx =>
    convexHull_min (fun x hx => by obtain ⟨j, rfl⟩ := hx; exact hle_mx j) hconv_upper hx
  let S : Set (Fin ext.d → ℝ) :=
    {y | y ∈ (ext.L : Set (Fin ext.d → ℝ)) ∧ ∀ k, 0 ≤ ext.g k y}
  have hproj : ext.π '' S = convexHull ℝ (Set.range v) := ext.proj_eq
  have hmem_P : ∀ y ∈ S, ext.π y ∈ convexHull ℝ (Set.range v) := fun y hy =>
    hproj.le (Set.mem_image_of_mem ext.π hy)
  let W : (Fin ext.d → ℝ) →ᵃ[ℝ] ℝ := w.toAffineMap.comp ext.π
  have W_eq : ∀ y, W y = w (ext.π y) := fun y => AffineMap.comp_apply _ _ _
  obtain ⟨ymin, hyminS, hymin⟩ : ∃ y0 : Fin ext.d → ℝ, y0 ∈ S ∧ W y0 = mn := by
    have hmem : mn ∈ s := Finset.min'_mem s hs
    obtain ⟨j0, -, hj0⟩ := Finset.mem_image.mp hmem
    have hP : v j0 ∈ ext.π '' S := by
      rw [hproj]
      exact subset_convexHull ℝ _ (Set.mem_range_self j0)
    obtain ⟨y0, hy0, hπ⟩ := hP
    exact ⟨y0, hy0, by rw [W_eq, hπ]; exact hj0⟩
  obtain ⟨ymax, hymaxS, hymax⟩ : ∃ y0 : Fin ext.d → ℝ, y0 ∈ S ∧ W y0 = mx := by
    have hmem : mx ∈ s := Finset.max'_mem s hs
    obtain ⟨j0, -, hj0⟩ := Finset.mem_image.mp hmem
    have hP : v j0 ∈ ext.π '' S := by
      rw [hproj]
      exact subset_convexHull ℝ _ (Set.mem_range_self j0)
    obtain ⟨y0, hy0, hπ⟩ := hP
    exact ⟨y0, hy0, by rw [W_eq, hπ]; exact hj0⟩
  let f1 : (Fin ext.d → ℝ) →ᵃ[ℝ] ℝ := W - AffineMap.const ℝ (Fin ext.d → ℝ) mn
  let f2 : (Fin ext.d → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (Fin ext.d → ℝ) mx - W
  have hf1_eval : ∀ y, f1 y = W y - mn := fun y => rfl
  have hf2_eval : ∀ y, f2 y = mx - W y := fun y => rfl
  obtain ⟨lam1, hlam1_nn, hlam1⟩ :=
    polyhedral_extension_unit_representation_aux ext.L ext.g f1 ymin hyminS.1 hyminS.2
      (fun y hyL hg => by
        have hyS : y ∈ S := ⟨hyL, hg⟩
        have := hP_lower (ext.π y) (hmem_P y hyS)
        rw [hf1_eval, W_eq]; linarith)
      (by rw [hf1_eval, hymin]; ring)
  obtain ⟨lam2, hlam2_nn, hlam2⟩ :=
    polyhedral_extension_unit_representation_aux ext.L ext.g f2 ymax hymaxS.1 hymaxS.2
      (fun y hyL hg => by
        have hyS : y ∈ S := ⟨hyL, hg⟩
        have := hP_upper (ext.π y) (hmem_P y hyS)
        rw [hf2_eval, W_eq]; linarith)
      (by rw [hf2_eval, hymax]; ring)
  refine ⟨fun k => (lam1 k + lam2 k) / (mx - mn), ?_, ?_⟩
  · intro k
    exact div_nonneg (by linarith [hlam1_nn k, hlam2_nn k]) hΔpos.le
  · intro y hyL
    have e1 := hlam1 y hyL
    have e2 := hlam2 y hyL
    have hsum : ∑ k, (lam1 k + lam2 k) * ext.g k y = mx - mn := by
      rw [show (∑ k, (lam1 k + lam2 k) * ext.g k y)
          = ∑ k, lam1 k * ext.g k y + ∑ k, lam2 k * ext.g k y from by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)]
      rw [← e1, ← e2]
      rw [hf1_eval, hf2_eval]; ring
    have hstep : ∑ k, ((lam1 k + lam2 k) / (mx - mn)) * ext.g k y
        = (∑ k, (lam1 k + lam2 k) * ext.g k y) / (mx - mn) := by
      rw [eq_comm, Finset.sum_div]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hstep, hsum, div_self (ne_of_gt hΔpos)]
