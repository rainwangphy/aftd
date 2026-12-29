import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergPivotMin
import AFTD.Kb.Tcs.AlternatingTverbergWeakTests
import AFTD.Kb.Tcs.AlternatingTverbergKernelDirection
import AFTD.Kb.Tcs.AlternatingTverbergContactDuality
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace

/-!
# alternating_tverberg_radial_contacts

Topic: combinatorics   Node: d8c7f9a8b765

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Contact optimization at a point with several individually blocked grants.

Suppose the granted points for each of at least two colors span an ordered simplex and admit strict separating tests. At a point v, adding v to any one of a nonempty proper subset B of the colors forces intersection. If B is a singleton also assume v lies outside at least one remaining hull. There are normalized weak tests of sum −1 with at least (r−1)(d+1) granted equalities, a common contact x of all colors in B, and a common contact y of all remaining colors. The negative sum T of the B tests at v is at least the size of B and strictly above one. Then v+(T−1)x=Ty, so each test at y on B equals its value at v divided by T and each test at x off B equals minus its value at v divided by T−1.
-/

set_option maxHeartbeats 3200000

/-- Suppose the granted points for each of at least two colors span an ordered simplex and admit strict separating tests. At a point v, adding v to any one of a nonempty proper subset B of the colors forces intersection. If B is a singleton also assume v lies outside at least one remaining hull. There are normalized weak tests of sum −1 with at least (r−1)(d+1) granted equalities, a common contact x of all colors in B, and a common contact y of all remaining colors. The negative sum T of the B tests at v is at least the size of B and strictly above one. Then v+(T−1)x=Ty, so each test at y on B equals its value at v divided by T and each test at x off B equals minus its value at v divided by T−1. -/
theorem alternating_tverberg_radial_contacts {d m r : ℕ} (hr : 2 ≤ r)
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (P : Fin m → Fin r → Prop)
    (hq : ∀ i, ∃ f : Fin (d+1) ↪o Fin m, ∀ j, P (f j) i)
    (v₀ : Fin d → ℝ) (B : Finset (Fin r)) (hB : B.Nonempty)
    (hout : ∃ i, i ∉ B)
    (hgap : 1 < B.card ∨ ∃ i ∉ B, v₀ ∉ convexHull ℝ (p '' {j | P j i}))
    (hblock : ∀ i ∈ B, ∃ u ∈ convexHull ℝ (insert v₀ (p '' {j | P j i})),
      ∀ l, l ≠ i → u ∈ convexHull ℝ (p '' {j | P j l}))
    (D : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ)
    (he : ∀ x, ∃ i, D i x ≤ c i)
    (hg : ∀ j i, P j i → c i < D i (p j)) :
    ∃ (F : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ)
      (S : Finset (Fin m × Fin r)),
      (∀ x, (∑ i, (F i x - a i)) = -1) ∧
      (∀ j i, P j i → a i ≤ F i (p j)) ∧
      (∀ z ∈ S, P z.1 z.2 ∧ F z.2 (p z.1) = a z.2) ∧
      r*(d+1) ≤ S.card+(d+1) ∧
      ∃ (T : ℝ) (x y : Fin d → ℝ),
        1 < T ∧ (B.card : ℝ) ≤ T ∧
        T = -∑ i ∈ B, (F i v₀ - a i) ∧
        v₀ + (T-1) • x = T • y ∧
        (∀ i ∈ B, x ∈ convexHull ℝ (p '' {j | P j i}) ∧ F i x = a i) ∧
        (∀ i ∉ B, y ∈ convexHull ℝ (p '' {j | P j i}) ∧ F i y = a i) ∧
        (∀ i ∈ B, T*(F i y - a i) = F i v₀ - a i) ∧
        ∀ i ∉ B, (T-1)*(F i x - a i) = -(F i v₀ - a i) := by
  classical
  let q := fun _ : Fin r => v₀
  let w : Fin r → ℝ := fun i => if i ∈ B then 1 else 0
  have hw (i) : 0 ≤ w i := by unfold w; split <;> norm_num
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
  have diag (e : E) (ha : e ∈ A) (hv : ∀ j ∈ I, 0 ≤ v e j) (i) (hi : i ∈ B) :
      f e v₀ i ≤ -1 := by
    obtain ⟨u,hu,hrest⟩ := hblock i hi
    have other (l) (hl : l ≠ i) : 0 ≤ f e u l := by
      apply sub_nonneg.mpr
      refine convexHull_min (t := {z | e.2 l ≤ e.1 l z}) ?_
        (convex_halfSpace_ge (e.1 l).toLinearMap.isLinear _) (hrest l hl)
      rintro _ ⟨j,hj,rfl⟩
      exact sub_nonneg.mp (hv (j,l) ((mem _).mpr hj))
    have ht := ha u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at ht
    have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase i, f e u j :=
      Finset.sum_nonneg fun j hj => other j (Finset.mem_erase.mp hj).1
    by_contra! h
    have hstrict : e.2 i - 1 < e.1 i u := by
      refine convexHull_min (t := {z | e.2 i - 1 < e.1 i z}) ?_
        (convex_halfSpace_gt (e.1 i).toLinearMap.isLinear _) hu
      rintro z (hz|⟨j,hj,rfl⟩)
      · change e.2 i - 1 < e.1 i z
        rw [hz]
        unfold f at h
        linarith only [h]
      · exact (sub_lt_self _ zero_lt_one).trans_le (sub_nonneg.mp (hv (j,i) ((mem _).mpr hj)))
    have hle : e.1 i u - e.2 i ≤ -1 := show f e u i ≤ -1 by linarith only [ht,hsum]
    linarith only [hle,hstrict]
  have lb (e : E) (ha : e ∈ A) (hv : ∀ j ∈ I, 0 ≤ v e j) : (∑ i, w i) ≤ C e := by
    unfold C
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : i ∈ B
    · simpa [q,w,h] using (neg_le_neg (diag e ha hv i h))
    · simp [w,h]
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
  · let K (i) := convexHull ℝ (p '' {j | P j i})
    have ne (i) : (K i).Nonempty := by
      obtain ⟨j,hj⟩ := hq i
      exact ⟨p (j 0),subset_convexHull ℝ _ ⟨_,hj 0,rfl⟩⟩
    have comp (i) : IsCompact (K i) := ((Set.toFinite _).image p).isCompact_convexHull ℝ
    have ht (i) : w i ≤ C e :=
      (Finset.single_le_sum (f := w) (fun j _ => hw j) (Finset.mem_univ i)).trans (lb e ha hv)
    have optK (G : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ)
        (hG : ∀ x, (∑ i, (G i x - a i)) = -1) (hK : ∀ i, ∀ x ∈ K i, a i ≤ G i x) :
        C e ≤ -∑ i, w i * (G i (q i) - a i) := by
      refine opt (G,a) hG ?_
      intro j hj
      exact sub_nonneg.mpr (hK j.2 _ (subset_convexHull ℝ _ ⟨j.1,(mem _).mp hj,rfl⟩))
    have ell (i) (x) (hx : x ∈ K i) : e.2 i ≤ e.1 i x := by
      refine convexHull_min (t := {z | e.2 i ≤ e.1 i z}) ?_
        (convex_halfSpace_ge (e.1 i).toLinearMap.isLinear _) hx
      rintro _ ⟨j,hj,rfl⟩
      exact sub_nonneg.mp (hv (j,i) ((mem _).mpr hj))
    obtain ⟨z,u,hu,eq,ev⟩ := alternating_tverberg_contact_duality hr K q w (C e) ne
      (fun i => convex_convexHull ℝ _) comp ht e.1 e.2 ha ell rfl optK
    let T := C e
    have sumw : (∑ i, w i) = (B.card : ℝ) := by simp [w]
    have hc : (B.card : ℝ) ≤ T := sumw ▸ lb e ha hv
    obtain ⟨i,hi⟩ := hB
    obtain ⟨j,hj⟩ := hout
    have onB (l) (hl : l ∈ B) : v₀ + (T-1) • u l = z := by
      simpa [q,w,hl,T] using eq l
    have offB (l) (hl : l ∉ B) : T • u l = z := by
      simpa [q,w,hl,T] using eq l
    have gt : 1 < T := by
      rcases hgap with h|⟨l,hl,hout'⟩
      · exact lt_of_lt_of_le (by exact_mod_cast h) hc
      · have ht' : 1 ≤ T := by simpa [T,w,hi] using ht i
        by_contra! hh
        have one := le_antisymm hh ht'
        have h : v₀ = u l := by simpa [one] using (onB i hi).trans (offB l hl).symm
        apply hout'
        rw [h]
        exact hu l
    have nz : T ≠ 0 := by linarith only [gt]
    have nz' : T-1 ≠ 0 := by linarith only [gt]
    have same (l) (hl : l ∈ B) : u i = u l :=
      smul_right_injective _ nz' (add_left_cancel ((onB i hi).trans (onB l hl).symm))
    have rest (l) (hl : l ∉ B) : u j = u l :=
      smul_right_injective _ nz ((offB j hj).trans (offB l hl).symm)
    refine ⟨T,u i,u j,gt,hc,?_,(onB i hi).trans (offB j hj).symm,?_,?_,?_,?_⟩
    · simp [T,C,q,w,f,ite_mul]
    · intro l hl
      rw [same l hl]
      refine ⟨hu l,sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left nz')⟩
      simpa [w,hl,T] using ev l l
    · intro l hl
      rw [rest l hl]
      refine ⟨hu l,sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left nz)⟩
      simpa [w,hl,T] using ev l l
    · intro l hl
      simpa [w,hl,hj,q,T] using ev j l
    · intro l hl
      simpa [w,hl,hi,q,T] using ev i l
