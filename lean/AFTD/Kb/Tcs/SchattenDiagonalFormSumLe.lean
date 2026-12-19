import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# schatten_diagonal_form_sum_le

Topic: quantum   Node: 7684c56021f9

Provenance: helper lemma. OP-3542. Abstract form of the orthogonalization and convexity argument in arXiv:2612.15316, Lemmas 5 and 13, for the four-cycle compression problem.

For a complex linear operator with an orthonormal eigenbasis and real eigenvalues, any finite family diagonal for its sesquilinear form with real diagonal d and unit vectors at nonzero entries satisfies ∑ |dᵢ|ᵖ ≤ ∑ |λⱼ|ᵖ for real p≥1. The vectors need not be mutually orthogonal for the ordinary inner product.
-/

set_option maxHeartbeats 1400000

namespace SChat
open Finset
open scoped InnerProductSpace ComplexConjugate
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [DecidableEq ι]

def space (v : ι → E) (s : Finset ι) := Submodule.span ℂ (v '' (s : Set ι))

omit [FiniteDimensional ℂ E] in
lemma residual (T : E →ₗ[ℂ] E) (v : ι → E) (d : ι → ℝ)
    (diag : ∀ i j, ⟪v i,T (v j)⟫_ℂ = if i=j then (d i:ℂ) else 0)
    (s : Finset ι) (pos : ∀ j ∈ s, 0 < d j) (i : ι) (hi : i ∉ s)
    {w : E} (hw : w ∈ space v s) :
    d i ≤ (⟪v i - w,T (v i - w)⟫_ℂ).re := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun _).mp hw
  have ne (j) (hj : j ∈ s) : i ≠ j := by rintro rfl; contradiction
  have a : ⟪v i,T (∑ j : s, c j • v j.val)⟫_ℂ = 0 := by
    rw [map_sum,inner_sum]
    exact sum_eq_zero fun j hj => by rw [map_smul,inner_smul_right,diag,if_neg (ne _ j.property),mul_zero]
  have b : ⟪∑ j : s, c j • v j.val,T (v i)⟫_ℂ = 0 := by
    rw [sum_inner]
    exact sum_eq_zero fun j hj => by rw [inner_smul_left,diag,if_neg (ne _ j.property).symm,mul_zero]
  have z : 0 ≤ (⟪∑ j : s, c j • v j.val,T (∑ j : s, c j • v j.val)⟫_ℂ).re := by
    rw [sum_inner,Complex.re_sum]
    apply sum_nonneg
    intro j hj
    rw [map_sum,inner_sum,sum_eq_single_of_mem j hj]
    · rw [map_smul,inner_smul_left,inner_smul_right,diag,if_pos rfl,←mul_assoc,mul_comm (conj _),Complex.mul_conj]
      simpa using mul_nonneg (Complex.normSq_nonneg (c j)) (pos _ j.property).le
    · intro l hl nej
      rw [map_smul,inner_smul_left,inner_smul_right,diag,if_neg (fun e => nej (Subtype.ext e.symm)),mul_zero,mul_zero]
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,diag,if_pos rfl,a,b]
  rw [sub_zero,zero_sub,sub_neg_eq_add,Complex.add_re,Complex.ofReal_re]
  exact le_add_of_nonneg_right z
end SChat

namespace SChat
open Finset
open scoped InnerProductSpace ComplexConjugate
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [DecidableEq ι]

lemma make_orthogonal (T : E →ₗ[ℂ] E) (v : ι → E) (d : ι → ℝ)
    (diag : ∀ i j, ⟪v i,T (v j)⟫_ℂ = if i=j then (d i:ℂ) else 0)
    (s : Finset ι) (pos : ∀ j ∈ s, 0 < d j) (unit : ∀ j ∈ s, ‖v j‖ = 1) :
    ∃ w : ι → E, (∀ j ∈ s, w j ∈ space v s ∧ ‖w j‖ = 1 ∧ d j ≤ (⟪w j,T (w j)⟫_ℂ).re) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪w i,w j⟫_ℂ = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v,by simp,by simp⟩
  | @insert i s hi ih =>
    have ii := mem_insert_self i s
    have ps : ∀ j ∈ s, 0 < d j := fun j hj => pos j (mem_insert_of_mem hj)
    obtain ⟨w,hw,ho⟩ := ih ps (fun j hj => unit j (mem_insert_of_mem hj))
    let K := space v s
    let y := v i - K.starProjection (v i)
    have dy : d i ≤ (⟪y,T y⟫_ℂ).re :=
      residual T v d diag s ps i hi (K.starProjection_apply_mem _)
    have ny : ‖y‖ ≤ 1 := by
      unfold y
      rw [← Submodule.starProjection_orthogonal_val]
      exact (Kᗮ.norm_starProjection_apply_le _).trans (unit i ii).le
    have nz : y ≠ 0 := by
      intro e
      have a := (pos i ii).trans_le dy
      simp [e] at a
    let m : ℝ := ‖y‖⁻¹
    let z := (m:ℂ) • y
    have normz : ‖z‖=1 := by
      simp [z,m,norm_smul,norm_ne_zero_iff.mpr nz]
    have dz : d i ≤ (⟪z,T z⟫_ℂ).re := by
      have one : 1 ≤ m := (one_le_inv₀ (norm_pos_iff.mpr nz)).mpr ny
      have step (a : ℝ) (ha : 0 ≤ a) : a ≤ m*a := le_mul_of_one_le_left ha one
      unfold z
      rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
          Complex.mul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_mul,sub_zero]
      have p := (pos i ii).le.trans dy
      exact dy.trans ((step _ p).trans (step _ (p.trans (step _ p))))
    have inc : K ≤ space v (insert i s) := by
      apply Submodule.span_mono
      exact Set.image_mono (by intro j hj; exact mem_insert_of_mem hj)
    have mz : z ∈ space v (insert i s) := by
      apply Submodule.smul_mem
      apply Submodule.sub_mem
      · exact Submodule.subset_span ⟨i,ii,rfl⟩
      · exact inc (K.starProjection_apply_mem _)
    have oz (j) (hj : j ∈ s) : ⟪w j,z⟫_ℂ = 0 := by
      have r : y ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal _
      have a := (K.mem_orthogonal y).mp r _ (hw j hj).1
      rw [show z=(m:ℂ) • y from rfl,inner_smul_right,a,mul_zero]
    refine ⟨fun j => if j=i then z else w j,?_,?_⟩
    · intro j hj
      dsimp only
      split
      · subst j; exact ⟨mz,normz,dz⟩
      · have h := hw j ((mem_insert.mp hj).resolve_left (by assumption))
        exact ⟨inc h.1,h.2⟩
    · intro j hj k hk ne
      dsimp only
      by_cases a : j=i
      · subst j
        have h := oz k ((mem_insert.mp hk).resolve_left ne.symm)
        rw [if_pos rfl,if_neg ne.symm,← inner_conj_symm,h,map_zero]
      by_cases b : k=i
      · subst k
        rw [if_neg a,if_pos rfl]
        exact oz j ((mem_insert.mp hj).resolve_left a)
      rw [if_neg a,if_neg b]
      exact ho j ((mem_insert.mp hj).resolve_left a) k ((mem_insert.mp hk).resolve_left b) ne
end SChat

namespace SChat
open Finset
open scoped InnerProductSpace ComplexConjugate
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [DecidableEq ι]

variable {κ : Type} [Fintype κ]

omit [FiniteDimensional ℂ E] in
lemma spectral_bound (T : E →ₗ[ℂ] E) (b : OrthonormalBasis κ ℂ E)
    (l : κ → ℝ) (eig : ∀ j, T (b j) = (l j:ℂ) • b j)
    (p : ℝ) (hp : 1 ≤ p) (u : E) (hn : ‖u‖=1) (a : ℝ)
    (ha : 0 ≤ a) (he : a ≤ (⟪u,T u⟫_ℂ).re) :
    a ^ p ≤ ∑ j, ‖⟪u,b j⟫_ℂ‖^2 * (max (l j) 0)^p := by
  have e : (⟪u,T u⟫_ℂ).re = ∑ j, ‖⟪u,b j⟫_ℂ‖^2 * l j := by
    conv_lhs => arg 1; arg 3; rw [← b.sum_repr' u]
    rw [map_sum,inner_sum,Complex.re_sum]
    apply sum_congr rfl
    intro j _
    rw [map_smul,eig,inner_smul_right,inner_smul_right,← inner_conj_symm (b j) u]
    rw [mul_comm (l j:ℂ), ←mul_assoc, mul_comm (conj _),Complex.mul_conj,Complex.sq_norm,
      ← Complex.ofReal_mul,Complex.ofReal_re]
  have hsum : ∑ j, ‖⟪u,b j⟫_ℂ‖^2 = 1 := by rw [b.sum_sq_norm_inner_left,hn,one_pow]
  have h : a ≤ ∑ j, ‖⟪u,b j⟫_ℂ‖^2 * max (l j) 0 := by
    rw [e] at he
    exact he.trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
  refine (Real.rpow_le_rpow ha h (by linarith)).trans ?_
  simpa only [smul_eq_mul] using
    (convexOn_rpow hp).map_sum_le (p:=fun j => max (l j) 0)
      (fun j _ => sq_nonneg _) hsum (fun j _ => Set.mem_Ici.mpr (le_max_right _ _))

lemma positive_sum [Fintype ι] (T : E →ₗ[ℂ] E) (b : OrthonormalBasis κ ℂ E)
    (l : κ → ℝ) (eig : ∀ j, T (b j) = (l j:ℂ) • b j)
    (v : ι → E) (d : ι → ℝ)
    (diag : ∀ i j, ⟪v i,T (v j)⟫_ℂ = if i=j then (d i:ℂ) else 0)
    (unit : ∀ j, d j ≠ 0 → ‖v j‖ = 1) (p : ℝ) (hp : 1 ≤ p) :
    ∑ i, (max (d i) 0)^p ≤ ∑ j, (max (l j) 0)^p := by
  let s := univ.filter fun i => 0 < d i
  have pos (i) (hi : i ∈ s) : 0 < d i := (mem_filter.mp hi).2
  obtain ⟨w,hw,ho⟩ := make_orthogonal T v d diag s pos (fun i hi => unit i (pos i hi).ne')
  have ort : Orthonormal ℂ (fun i : s => w i) :=
    ⟨fun i => (hw _ i.property).2.1,fun i j ne =>
      ho _ i.property _ j.property (fun h => ne (Subtype.ext h))⟩
  have eq : ∑ i, (max (d i) 0)^p = ∑ i : s, (d i)^p := by
    rw [← sum_subset (subset_univ s) (by
      intro i _ hi
      have hn : d i ≤ 0 := by simpa [s] using hi
      rw [max_eq_right hn,Real.zero_rpow (by linarith : p ≠ 0)])]
    change ∑ i ∈ s, (max (d i) 0)^p = ∑ i ∈ s.attach, (d i)^p
    rw [sum_attach s (fun i => (d i)^p)]
    exact sum_congr rfl fun i hi => by rw [max_eq_left (pos i hi).le]
  rw [eq]
  calc
    _ ≤ ∑ i : s, ∑ j, ‖⟪w i,b j⟫_ℂ‖^2 * (max (l j) 0)^p := by
      apply sum_le_sum
      intro i _
      exact spectral_bound T b l eig p hp (w i) (hw _ i.property).2.1 _ (pos _ i.property).le
        (hw _ i.property).2.2
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← sum_mul]
      have bound : ∑ i : s, ‖⟪w i,b j⟫_ℂ‖^2 ≤ 1 := by
        simpa only [b.orthonormal.1 j,one_pow] using ort.sum_inner_products_le (s:=univ) (b j)
      exact mul_le_of_le_one_left (Real.rpow_nonneg (le_max_right _ _) _) bound
end SChat

open scoped InnerProductSpace in
theorem schatten_diagonal_form_sum_le
    {E ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : E →ₗ[ℂ] E) (b : OrthonormalBasis κ ℂ E)
    (l : κ → ℝ) (eig : ∀ j, T (b j) = (l j:ℂ) • b j)
    (v : ι → E) (d : ι → ℝ)
    (diag : ∀ i j, ⟪v i,T (v j)⟫_ℂ = if i=j then (d i:ℂ) else 0)
    (unit : ∀ j, d j ≠ 0 → ‖v j‖ = 1) (p : ℝ) (hp : 1 ≤ p) :
    ∑ i, |d i|^p ≤ ∑ j, |l j|^p := by
  have pos := SChat.positive_sum T b l eig v d diag unit p hp
  have neg := SChat.positive_sum (-T) b (fun j => -l j) (by
    intro j
    simp [eig]) v (fun i => -d i) (by
      intro i j
      simp only [LinearMap.neg_apply,inner_neg_right,diag,Complex.ofReal_neg]
      split <;> simp) (fun j hj => unit j (neg_ne_zero.mp hj)) p hp
  have split_abs (x : ℝ) : |x|^p = (max x 0)^p + (max (-x) 0)^p := by
    have h : p ≠ 0 := by linarith
    rcases le_total 0 x with a|a
    · rw [abs_of_nonneg a,max_eq_left a,max_eq_right (neg_nonpos.mpr a),Real.zero_rpow h,add_zero]
    · rw [abs_of_nonpos a,max_eq_right a,max_eq_left (neg_nonneg.mpr a),Real.zero_rpow h,zero_add]
  simp_rw [split_abs,Finset.sum_add_distrib]
  exact add_le_add pos neg
