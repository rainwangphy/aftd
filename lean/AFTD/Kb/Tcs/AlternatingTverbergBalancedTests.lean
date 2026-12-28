import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergKernelDirection
import AFTD.Kb.Tcs.AlternatingTverbergWeakTests
import AFTD.Kb.Tcs.AlternatingTverbergStep
import AFTD.Kb.Tcs.AlternatingTverbergPivotMin
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace

/-!
# alternating_tverberg_balanced_tests

Topic: combinatorics   Node: 3633fd1f1673

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For r separated finite sets of at least d+1 rows each on a homogeneous sequence, assume any r−1 hulls intersect. Weak affine tests with strictly negative sum can be chosen with at least (r−1)(d+1) designated equalities. Among the equalities for any test, every other test takes a strictly negative value somewhere.
-/

set_option maxHeartbeats 2800000

/-- For r separated finite sets of at least d+1 rows each on a homogeneous sequence, assume any r−1 hulls intersect. Weak affine tests with strictly negative sum can be chosen with at least (r−1)(d+1) designated equalities. Among the equalities for any test, every other test takes a strictly negative value somewhere. -/
theorem alternating_tverberg_balanced_tests {d m r : ℕ} (hr : 2 ≤ r)
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (P : Fin m → Fin r → Prop)
    (hq : ∀ i, ∃ f : Fin (d+1) ↪o Fin m, ∀ j, P (f j) i)
    (hmin : ∀ i, ∃ x, ∀ l, l ≠ i → x ∈ convexHull ℝ (p '' {j | P j l}))
    (D : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ)
    (he : ∀ x, ∃ i, D i x ≤ c i)
    (hg : ∀ j i, P j i → c i < D i (p j)) :
    ∃ (F : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ)
      (S : Finset (Fin m × Fin r)),
      (∀ x, (∑ i, (F i x - a i)) < 0) ∧
      (∀ j i, P j i → a i ≤ F i (p j)) ∧
      (∀ z ∈ S, P z.1 z.2 ∧ F z.2 (p z.1) = a z.2) ∧
      r*(d+1) ≤ S.card+(d+1) ∧
      ∀ i l, i ≠ l → ∃ j, (j,i) ∈ S ∧ F l (p j) < a l := by
  classical
  choose q hq' using hmin
  obtain ⟨L,b,hL,hb⟩ := alternating_tverberg_weak_tests hr p P D c he hg
  let E := (Fin r → (Fin d → ℝ) →L[ℝ] ℝ) × (Fin r → ℝ)
  let f (v : E) (x : Fin d → ℝ) (i : Fin r) := v.1 i x - v.2 i
  let v (e : E) (z : Fin m × Fin r) := f e (p z.1) z.2
  let A : Set E := {e | ∀ x, ∑ i, f e x i = ∑ i, (L i x - b i)}
  let I := Finset.univ.filter fun z : Fin m × Fin r => P z.1 z.2
  let C (e : E) := -∑ i, f e (q i) i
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
    · unfold C
      simp_rw [ev]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib (f := fun i => f y (q i) i) (g := fun i => f x (q i) i)]
      ring
  have feasible : ∃ e ∈ A, ∀ j ∈ I, 0 ≤ v e j :=
    ⟨(L,b),fun _ => rfl,fun j hj => sub_nonneg.mpr (hb _ _ ((mem j).mp hj))⟩
  have other (e : E) (hv : ∀ j ∈ I, 0 ≤ v e j) (i l) (hl : l ≠ i) :
      0 ≤ f e (q i) l := by
    apply sub_nonneg.mpr
    refine convexHull_min (t := {y | e.2 l ≤ e.1 l y}) ?_
      (convex_halfSpace_ge (e.1 l).toLinearMap.isLinear _) (hq' i l hl)
    rintro _ ⟨j,hj,rfl⟩
    exact sub_nonneg.mp (hv (j,l) ((mem _).mpr hj))
  have diag (e : E) (ha : e ∈ A) (hv : ∀ j ∈ I, 0 ≤ v e j) (i) :
      f e (q i) i < 0 := by
    by_contra! h
    apply (hL (q i)).not_ge
    rw [← ha (q i)]
    exact Finset.sum_nonneg fun j _ => if hji : j = i then hji ▸ h else other e hv i j hji
  have low (e : E) (ha : e ∈ A) (hv : ∀ j ∈ I, 0 ≤ v e j) : 0 ≤ C e :=
    neg_nonneg.mpr (Finset.sum_nonpos fun i _ => (diag e ha hv i).le)
  obtain ⟨e,ha,hv,opt,fix⟩ := alternating_tverberg_pivot_min I A v C move feasible low
  let S := I.filter fun z => v e z = 0
  have tight (z) : z ∈ S ↔ z ∈ I ∧ v e z = 0 := Finset.mem_filter
  refine ⟨e.1,e.2,S,fun x => (ha x).trans_lt (hL x),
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
  · intro i l hil
    by_contra! bad
    let g (x : Fin d → ℝ) (j : Fin r) :=
      (if j=i then f e x l else 0) - (if j=l then f e x l else 0)
    let G (z : Fin m × Fin r) := g (p z.1) z.2
    have hz (z) (hI : z ∈ I) (h0 : v e z = 0) : 0 ≤ G z := by
      rcases z with ⟨b,j⟩
      by_cases hj : j = i
      · subst j
        simp only [G,g,if_pos rfl,if_neg hil,sub_zero]
        exact sub_nonneg.mpr (bad b ((tight _).mpr ⟨hI,h0⟩))
      by_cases h' : j = l
      · subst j
        change f e (p b) l = 0 at h0
        simp [G,g,h0]
      simp [G,g,hj,h']
    obtain ⟨t,ht,hv'⟩ : ∃ t : ℝ, 0 < t ∧ ∀ z ∈ I, 0 ≤ v e z + t*G z := by
      by_cases h : ∃ z ∈ I, G z < 0
      · obtain ⟨t,ht,hv',_⟩ := alternating_tverberg_step I (v e) G hv hz h
        exact ⟨t,ht,hv'⟩
      push Not at h
      exact ⟨1,one_pos,fun z hI => add_nonneg (hv z hI) (by simpa using h z hI)⟩
    let y : E := (fun j => e.1 j + t •
        ((if j=i then e.1 l else 0) - (if j=l then e.1 l else 0)),
      fun j => e.2 j + t*((if j=i then e.2 l else 0) - (if j=l then e.2 l else 0)))
    have ev (x j) : f y x j = f e x j + t*g x j := by
      by_cases h₁ : j=i <;> by_cases h₂ : j=l <;>
        simp [f,y,g,h₁,h₂,hil,hil.symm,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply] <;> ring
    have hy : y ∈ A := by
      intro x
      simp_rw [ev]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,ha x]
      simp [g,Finset.sum_sub_distrib]
    have ho := opt y hy (fun z hI => by unfold v; rw [ev]; exact hv' z hI)
    have hs : ∑ j, g (q j) j = f e (q i) l - f e (q l) l := by
      simp [g,Finset.sum_sub_distrib]
    unfold C at ho
    simp_rw [ev] at ho
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hs] at ho
    have hpos := mul_pos ht (sub_pos.mpr ((diag e ha hv l).trans_le (other e hv i l hil.symm)))
    linarith
