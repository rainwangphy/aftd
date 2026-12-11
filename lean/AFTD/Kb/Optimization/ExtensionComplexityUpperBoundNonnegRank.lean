import AFTD.Prelude
import AFTD.Kb.Optimization.PolyhedralExtension
import AFTD.Kb.Optimization.ExtensionComplexity
import AFTD.Kb.Optimization.MatrixNonnegRank
import AFTD.Kb.Optimization.PolyhedralExtensionNonnegFactorization
import AFTD.Kb.Optimization.HasNonnegFactorization
import AFTD.Kb.Tcs.G

/-!
# extension_complexity_upper_bound_nonneg_rank

Topic: integer_programming   Node: 4c22a259e593

Provenance: formalization of a published result. Source: arXiv:2612.14834 Lemma 2.1

Let P = conv{v_j : j ∈ J} ⊂ ℝ^m be the convex hull of finitely many points with at least two distinct, and let h_i : ℝ^m → ℝ for i ∈ I be affine functions satisfying h_i(v_j) ≥ 0 for all i ∈ I and j ∈ J. Then the slack matrix S = (h_i(v_j))_{i ∈ I, j ∈ J} satisfies rank_+(S) ≤ xc(P).
-/

open scoped BigOperators

def extension_complexity_upper_bound_nonneg_rank_sumLinear (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin d, LinearMap.proj i

lemma extension_complexity_upper_bound_nonneg_rank_sumLinear_apply (d : ℕ) (y : Fin d → ℝ) :
    extension_complexity_upper_bound_nonneg_rank_sumLinear d y = ∑ i, y i := by
  dsimp [extension_complexity_upper_bound_nonneg_rank_sumLinear]
  rw [LinearMap.sum_apply]
  rfl

def extension_complexity_upper_bound_nonneg_rank_aff_proj (d : ℕ) (i : Fin d) : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) i).toAffineMap

def extension_complexity_upper_bound_nonneg_rank_aff_sum_ge_one (d : ℕ) : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  (extension_complexity_upper_bound_nonneg_rank_sumLinear d).toAffineMap - AffineMap.const ℝ (Fin d → ℝ) 1

def extension_complexity_upper_bound_nonneg_rank_aff_sum_le_one (d : ℕ) : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (Fin d → ℝ) 1 - (extension_complexity_upper_bound_nonneg_rank_sumLinear d).toAffineMap

def extension_complexity_upper_bound_nonneg_rank_g_all (d : ℕ) : Fin (d + 2) → (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  Fin.snoc (Fin.snoc (extension_complexity_upper_bound_nonneg_rank_aff_proj d)
    (extension_complexity_upper_bound_nonneg_rank_aff_sum_ge_one d))
    (extension_complexity_upper_bound_nonneg_rank_aff_sum_le_one d)

lemma extension_complexity_upper_bound_nonneg_rank_g_all_proj (d : ℕ) (i : Fin d) (y : Fin d → ℝ) :
    extension_complexity_upper_bound_nonneg_rank_g_all d i.castSucc.castSucc y = y i := by
  simp [extension_complexity_upper_bound_nonneg_rank_g_all,
    extension_complexity_upper_bound_nonneg_rank_aff_proj]

lemma extension_complexity_upper_bound_nonneg_rank_g_all_ge_one (d : ℕ) (y : Fin d → ℝ) :
    extension_complexity_upper_bound_nonneg_rank_g_all d (Fin.last d).castSucc y = (∑ i, y i) - 1 := by
  simp [extension_complexity_upper_bound_nonneg_rank_g_all,
    extension_complexity_upper_bound_nonneg_rank_aff_sum_ge_one,
    extension_complexity_upper_bound_nonneg_rank_sumLinear_apply]

lemma extension_complexity_upper_bound_nonneg_rank_g_all_le_one (d : ℕ) (y : Fin d → ℝ) :
    extension_complexity_upper_bound_nonneg_rank_g_all d (Fin.last (d + 1)) y = 1 - ∑ i, y i := by
  simp [extension_complexity_upper_bound_nonneg_rank_g_all,
    extension_complexity_upper_bound_nonneg_rank_aff_sum_le_one,
    extension_complexity_upper_bound_nonneg_rank_sumLinear_apply]

lemma extension_complexity_upper_bound_nonneg_rank_mem_stdSimplex_iff (d : ℕ) (y : Fin d → ℝ) :
    (∀ k : Fin (d + 2), 0 ≤ extension_complexity_upper_bound_nonneg_rank_g_all d k y) ↔
      y ∈ stdSimplex ℝ (Fin d) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h (i.castSucc.castSucc)
      rw [extension_complexity_upper_bound_nonneg_rank_g_all_proj] at this
      exact this
    · have h1 := h (Fin.last d).castSucc
      rw [extension_complexity_upper_bound_nonneg_rank_g_all_ge_one] at h1
      have h2 := h (Fin.last (d + 1))
      rw [extension_complexity_upper_bound_nonneg_rank_g_all_le_one] at h2
      linarith
  · intro ⟨hy0, hy1⟩ k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · rw [extension_complexity_upper_bound_nonneg_rank_g_all_le_one]
      linarith
    · refine Fin.lastCases ?_ (fun k'' => ?_) k'
      · rw [extension_complexity_upper_bound_nonneg_rank_g_all_ge_one]
        linarith
      · rw [extension_complexity_upper_bound_nonneg_rank_g_all_proj]
        exact hy0 k''

def extension_complexity_upper_bound_nonneg_rank_myLinearMap {m n : ℕ} (u : Fin n → Fin m → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  ∑ i : Fin n, (LinearMap.proj (R := ℝ) i).smulRight (u i)

lemma extension_complexity_upper_bound_nonneg_rank_myLinearMap_basis {m n : ℕ}
    (u : Fin n → Fin m → ℝ) (i : Fin n) :
    extension_complexity_upper_bound_nonneg_rank_myLinearMap u (fun j => if i = j then 1 else 0) = u i := by
  dsimp [extension_complexity_upper_bound_nonneg_rank_myLinearMap]
  rw [LinearMap.sum_apply]
  simp

lemma extension_complexity_upper_bound_nonneg_rank_myLinearMap_image_stdSimplex {m n : ℕ}
    (u : Fin n → Fin m → ℝ) :
    (extension_complexity_upper_bound_nonneg_rank_myLinearMap u) '' (stdSimplex ℝ (Fin n)) =
      convexHull ℝ (Set.range u) := by
  classical
  rw [← convexHull_basis_eq_stdSimplex, LinearMap.image_convexHull, ← Set.range_comp]
  apply congr_arg
  ext x
  simp [extension_complexity_upper_bound_nonneg_rank_myLinearMap_basis]

lemma extension_complexity_upper_bound_nonneg_rank_exists_polyhedral_extension
    {m : ℕ} {J : Type*} [Finite J] (v : J → Fin m → ℝ) :
    ∃ r : ℕ, Nonempty (PolyhedralExtension (convexHull ℝ (Set.range v)) r) := by
  classical
  cases nonempty_fintype J
  let d := Fintype.card J
  let e : Fin d ≃ J := (Fintype.equivFin J).symm
  let u := v ∘ e
  have hu_range : Set.range u = Set.range v := e.surjective.range_comp v
  let L : AffineSubspace ℝ (Fin d → ℝ) := ⊤
  let g := extension_complexity_upper_bound_nonneg_rank_g_all d
  let π : (Fin d → ℝ) →ᵃ[ℝ] (Fin m → ℝ) :=
    (extension_complexity_upper_bound_nonneg_rank_myLinearMap u).toAffineMap
  have hset : {y ∈ (L : Set (Fin d → ℝ)) | ∀ k, 0 ≤ g k y} = stdSimplex ℝ (Fin d) := by
    ext y
    constructor
    · rintro ⟨-, hg⟩
      exact (extension_complexity_upper_bound_nonneg_rank_mem_stdSimplex_iff d y).mp hg
    · intro hy
      exact ⟨AffineSubspace.mem_top ℝ (Fin d → ℝ) y,
        (extension_complexity_upper_bound_nonneg_rank_mem_stdSimplex_iff d y).mpr hy⟩
  have hproj : π '' {y ∈ (L : Set (Fin d → ℝ)) | ∀ k, 0 ≤ g k y} = convexHull ℝ (Set.range v) := by
    rw [hset]
    change (extension_complexity_upper_bound_nonneg_rank_myLinearMap u) '' (stdSimplex ℝ (Fin d)) =
      convexHull ℝ (Set.range v)
    rw [extension_complexity_upper_bound_nonneg_rank_myLinearMap_image_stdSimplex, hu_range]
  exact ⟨d + 2, ⟨⟨d, L, g, π, hproj⟩⟩⟩

/-- The extension complexity of a polytope upper bounds the nonnegative rank of any valid slack matrix. -/
theorem extension_complexity_upper_bound_nonneg_rank
    {m : ℕ} {I J : Type*} [Finite J]
    (v : J → Fin m → ℝ)
    (h_distinct : ∃ j₁ j₂ : J, v j₁ ≠ v j₂)
    (h : I → (Fin m → ℝ) →ᵃ[ℝ] ℝ)
    (h_valid : ∀ i j, 0 ≤ h i (v j)) :
    matrix_nonneg_rank (Matrix.of fun i j => h i (v j)) ≤
      extension_complexity (convexHull ℝ (Set.range v)) := by
  obtain ⟨r, hr⟩ := extension_complexity_upper_bound_nonneg_rank_exists_polyhedral_extension v
  have h_nonempty : {r : ℕ | Nonempty (PolyhedralExtension (convexHull ℝ (Set.range v)) r)}.Nonempty :=
    ⟨r, hr⟩
  have h_mem := Nat.sInf_mem h_nonempty
  obtain ⟨ext⟩ := h_mem
  have h_fact := polyhedral_extension_nonneg_factorization v h_distinct h h_valid ext
  exact Nat.sInf_le h_fact
