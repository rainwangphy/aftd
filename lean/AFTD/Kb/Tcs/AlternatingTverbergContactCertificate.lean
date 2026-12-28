import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergPivotMin
import AFTD.Kb.Tcs.AlternatingTverbergWeakTests
import AFTD.Kb.Tcs.AlternatingTverbergKernelDirection
import AFTD.Kb.Tcs.AlternatingTverbergContactDuality
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace

/-!
# alternating_tverberg_contact_certificate

Topic: combinatorics   Node: 157ff0a97bb9

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For a separated family of finite point sets on a homogeneous sequence, each spanning and every proper subfamily meeting in convex hull, choose proper intersection points qᵢ and weights wᵢ ≥ 0. There are affine tests summing to −1 with at least (r−1)(d+1) prescribed contacts. At weighted deficit T the translated hulls wᵢqᵢ+(T−wᵢ)Kᵢ meet, with explicit test values at the preimages.
-/

set_option maxHeartbeats 2800000

/-- For a separated family of finite point sets on a homogeneous sequence, each spanning and every proper subfamily meeting in convex hull, choose proper intersection points qᵢ and weights wᵢ ≥ 0. There are affine tests summing to −1 with at least (r−1)(d+1) prescribed contacts. At weighted deficit T the translated hulls wᵢqᵢ+(T−wᵢ)Kᵢ meet, with explicit test values at the preimages. -/
theorem alternating_tverberg_contact_certificate {d m r : ℕ} (hr : 2 ≤ r)
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (P : Fin m → Fin r → Prop)
    (hq : ∀ i, ∃ f : Fin (d+1) ↪o Fin m, ∀ j, P (f j) i)
    (q : Fin r → Fin d → ℝ) (hq' : ∀ i l, l ≠ i → q i ∈ convexHull ℝ (p '' {j | P j l}))
    (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i)
    (D : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ)
    (he : ∀ x, ∃ i, D i x ≤ c i)
    (hg : ∀ j i, P j i → c i < D i (p j)) :
    ∃ (F : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ)
      (S : Finset (Fin m × Fin r)),
      (∀ x, (∑ i, (F i x - a i)) = -1) ∧
      (∀ j i, P j i → a i ≤ F i (p j)) ∧
      (∀ z ∈ S, P z.1 z.2 ∧ F z.2 (p z.1) = a z.2) ∧
      r*(d+1) ≤ S.card+(d+1) ∧
      let T := -∑ i, w i * (F i (q i) - a i)
      (∑ i, w i) ≤ T ∧
      ∃ (z : Fin d → ℝ) (x : Fin r → Fin d → ℝ),
        (∀ i, x i ∈ convexHull ℝ (p '' {j | P j i})) ∧
        (∀ i, w i • q i + (T-w i) • x i = z) ∧
        (∀ i l, (T-w i)*(F l (x i) - a l) =
          w l*(F l (q l) - a l) - w i*(F l (q i) - a l)) := by
  classical
  obtain ⟨L,b,hL,hb⟩ := alternating_tverberg_weak_tests hr p P D c he hg
  let E := (Fin r → (Fin d → ℝ) →L[ℝ] ℝ) × (Fin r → ℝ)
  let f (v : E) (x : Fin d → ℝ) (i : Fin r) := v.1 i x - v.2 i
  let v (e : E) (z : Fin m × Fin r) := f e (p z.1) z.2
  let A : Set E := {e | ∀ x, ∑ i, f e x i = -1}
  let I := Finset.univ.filter fun z : Fin m × Fin r => P z.1 z.2
  let C (e : E) := -∑ i, w i * f e (q i) i
  have mem (z) : z ∈ I ↔ P z.1 z.2 := by simp [I]
  have move (x) (hx : x ∈ A) (y) (hy : y ∈ A) (t : ℝ) : ∃ z ∈ A,
      (∀ j, v z j = v x j + t*(v y j - v x j)) ∧ C z = C x + t*(C y-C x) := by
    let z : E := (fun i => x.1 i + t • (y.1 i - x.1 i),fun i => x.2 i + t*(y.2 i - x.2 i))
    have ev (u i) : f z u i = f x u i + t*(f y u i - f x u i) := by
      simp only [f,z,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    refine ⟨z,?_,fun j => ev _ _,?_⟩
    · intro u
      simp_rw [ev]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib (f := f y u) (g := f x u),hx u,hy u,
        sub_self,mul_zero,add_zero]
    · have cost (i) : w i * f z (q i) i = w i * f x (q i) i +
          t * (w i * f y (q i) i - w i * f x (q i) i) := by rw [ev]; ring
      unfold C
      simp_rw [cost]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,
        Finset.sum_sub_distrib (f := fun i => w i * f y (q i) i) (g := fun i => w i * f x (q i) i)]
      ring
  have feasible : ∃ e ∈ A, ∀ j ∈ I, 0 ≤ v e j := by
    let B := ∑ i, b i
    have hB : 0 < B := by
      have h := hL 0
      simpa [Finset.sum_neg_distrib,B] using h
    have zero (x : Fin d → ℝ) : ∑ i, L i x = 0 := by
      by_contra h
      have h' := hL ((B/(∑ i, L i x)) • x)
      rw [Finset.sum_sub_distrib] at h'
      simp only [map_smul,smul_eq_mul,← Finset.mul_sum,div_mul_cancel₀ _ h] at h'
      exact (lt_irrefl (0:ℝ)) (by simpa [B] using h')
    refine ⟨(fun i => B⁻¹ • L i, fun i => B⁻¹ * b i),?_,?_⟩
    · intro x
      simp only [f,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
        ← Finset.mul_sum,zero,mul_zero,zero_sub]
      exact congrArg Neg.neg (inv_mul_cancel₀ hB.ne')
    · intro j hj
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hb _ _ ((mem j).mp hj)) (inv_pos.mpr hB).le)
  have other (e : E) (hv : ∀ j ∈ I, 0 ≤ v e j) (i l) (hl : l ≠ i) :
      0 ≤ f e (q i) l := by
    apply sub_nonneg.mpr
    refine convexHull_min (t := {y | e.2 l ≤ e.1 l y}) ?_
      (convex_halfSpace_ge (e.1 l).toLinearMap.isLinear _) (hq' i l hl)
    rintro _ ⟨j,hj,rfl⟩
    exact sub_nonneg.mp (hv (j,l) ((mem _).mpr hj))
  have diag (e : E) (ha : e ∈ A) (hv : ∀ j ∈ I, 0 ≤ v e j) (i) :
      f e (q i) i ≤ -1 := by
    have h := ha (q i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase i, f e (q i) j :=
      Finset.sum_nonneg fun j hj => other e hv i j (Finset.mem_erase.mp hj).1
    linarith
  have lb (e : E) (ha : e ∈ A) (hv : ∀ j ∈ I, 0 ≤ v e j) : (∑ i, w i) ≤ C e := by
    unfold C
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    linarith [mul_le_mul_of_nonneg_left (diag e ha hv i) (hw i)]
  have low (e : E) (ha : e ∈ A) (hv : ∀ j ∈ I, 0 ≤ v e j) : 0 ≤ C e :=
    (Finset.sum_nonneg fun i _ => hw i).trans (lb e ha hv)
  obtain ⟨e,ha,hv,opt,fix⟩ := alternating_tverberg_pivot_min I A v C move feasible low
  let S := I.filter fun z => v e z = 0
  have tight (z) : z ∈ S ↔ z ∈ I ∧ v e z = 0 := Finset.mem_filter
  refine ⟨e.1,e.2,S,ha,
    fun j i h => sub_nonneg.mp (hv (j,i) ((mem _).mpr h)),?_,?_,?_⟩
  · intro z hz
    exact ⟨(mem z).mp ((tight z).mp hz).1,sub_eq_zero.mp ((tight z).mp hz).2⟩
  · by_contra! hsmall
    obtain ⟨G,a,hG,hg',z,hP,hz⟩ := alternating_tverberg_kernel_direction p hp P hq S hsmall
    let y : E := (fun i => e.1 i + G i,fun i => e.2 i + a i)
    have ev (x i) : f y x i = f e x i + (G i x - a i) := by
      simp only [f,y,ContinuousLinearMap.add_apply]
      ring
    have hy : y ∈ A := by
      intro x
      simp_rw [ev]
      rw [Finset.sum_add_distrib,hG,add_zero,ha x]
    have h : v y z = v e z := fix y hy (by
      intro j hj hj0
      unfold v at *
      rw [ev,hg' j ((tight j).mpr ⟨hj,hj0⟩),hj0]
      ring) z ((mem z).mpr hP)
    unfold v at h
    rw [ev] at h
    exact hz (sub_eq_zero.mp (add_eq_left.mp h))
  · refine ⟨lb e ha hv,?_⟩
    let K (i) := convexHull ℝ (p '' {j | P j i})
    have ne (i) : (K i).Nonempty := by
      obtain ⟨j,hj⟩ := hq i
      exact ⟨p (j 0),subset_convexHull ℝ _ ⟨_,hj 0,rfl⟩⟩
    have comp (i) : IsCompact (K i) := ((Set.toFinite _).image p).isCompact_convexHull ℝ
    have ht (i) : w i ≤ C e :=
      (Finset.single_le_sum (f := w) (fun j _ => hw j) (Finset.mem_univ i)).trans (lb e ha hv)
    refine alternating_tverberg_contact_duality hr K q w (C e) ne
      (fun i => convex_convexHull ℝ _) comp ht e.1 e.2 ha ?_ rfl ?_
    · intro i x hx
      refine convexHull_min (t := {y | e.2 i ≤ e.1 i y}) ?_
        (convex_halfSpace_ge (e.1 i).toLinearMap.isLinear _) hx
      rintro _ ⟨j,hj,rfl⟩
      exact sub_nonneg.mp (hv (j,i) ((mem _).mpr hj))
    · intro G a hG hK
      refine opt (G,a) hG ?_
      intro j hj
      exact sub_nonneg.mpr (hK j.2 _ (subset_convexHull ℝ _ ⟨j.1,(mem _).mp hj,rfl⟩))
