import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergContactCertificate
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal

/-!
# alternating_tverberg_lex_contacts

Topic: combinatorics   Node: da6e7922b80a

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Fix a distinguished color among r ≥ 2 separated finite sets of at least d+1 rows each on a homogeneous sequence. Assume every proper subfamily meets in convex hull. There are normalized tests summing to −1 with at least (r−1)(d+1) designated contacts. The contact hulls other than the distinguished one meet, and each contact hull contains a point strictly negative on every other test.
-/

set_option maxHeartbeats 3800000
open Filter Topology

/-- Fix a distinguished color among r ≥ 2 separated finite sets of at least d+1 rows each on a homogeneous sequence. Assume every proper subfamily meets in convex hull. There are normalized tests summing to −1 with at least (r−1)(d+1) designated contacts. The contact hulls other than the distinguished one meet, and each contact hull contains a point strictly negative on every other test. -/
theorem alternating_tverberg_lex_contacts {d m r : ℕ} (hr : 2 ≤ r)
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (P : Fin m → Fin r → Prop)
    (hsp : ∀ i, ∃ f : Fin (d+1) ↪o Fin m, ∀ j, P (f j) i)
    (hmin : ∀ i, ∃ x, ∀ l, l ≠ i → x ∈ convexHull ℝ (p '' {j | P j l}))
    (D : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (he : ∀ x, ∃ i, D i x ≤ b i)
    (hg : ∀ j i, P j i → b i < D i (p j)) (c : Fin r) :
    ∃ (F : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ)
      (S : Finset (Fin m × Fin r)) (y : Fin d → ℝ),
      (∀ x, (∑ i, (F i x - a i)) = -1) ∧
      (∀ j i, P j i → a i ≤ F i (p j)) ∧
      (∀ z ∈ S, P z.1 z.2 ∧ F z.2 (p z.1) = a z.2) ∧
      r*(d+1) ≤ S.card+(d+1) ∧
      (∀ i, i ≠ c → y ∈ convexHull ℝ (p '' {j | P j i ∧ F i (p j) = a i})) ∧
      (∀ i, ∃ x ∈ convexHull ℝ (p '' {j | P j i ∧ F i (p j) = a i}),
        ∀ l, l ≠ i → F l x < a l) := by
  classical
  choose q hq using hmin
  obtain ⟨j,hj⟩ : ∃ j : Fin r, j ≠ c := by
    by_cases e : c.val=0
    · exact ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0,by omega⟩,by intro h; have := congrArg Fin.val h; simp at this; omega⟩
  let face (R : Fin r → Set (Fin m)) (i) := convexHull ℝ (p '' R i)
  let ok (R : Fin r → Set (Fin m)) :=
    ∃ (F : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ) (S : Finset (Fin m × Fin r)),
      (∀ i, R i = {k | P k i ∧ F i (p k) = a i}) ∧
      (∀ x, (∑ i, (F i x - a i)) = -1) ∧ (∀ k i, P k i → a i ≤ F i (p k)) ∧
      (∀ z ∈ S, P z.1 z.2 ∧ F z.2 (p z.1) = a z.2) ∧ r*(d+1) ≤ S.card+(d+1) ∧
      (∀ i, ∃ x ∈ face R i, ∀ l, l ≠ i → F l x < a l)
  let shift (R : Fin r → Set (Fin m)) := {t : ℝ | ∃ u ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ face R j,
      ∀ i, i ≠ c → y + (u*t) • (q j - q i) ∈ face R i}
  have closed (R) : IsClosed (shift R) := by
    have cp (i) : IsCompact (face R i) := ((Set.toFinite _).image p).isCompact_convexHull ℝ
    letI : CompactSpace (face R j) := isCompact_iff_compactSpace.mp (cp _)
    let W := {v : ℝ × ↥(Set.Icc (0:ℝ) 1) × ↥(face R j) | ∀ i, i ≠ c →
      (v.2.2.val + (v.2.1.val*v.1) • (q j - q i)) ∈ face R i}
    have cl : IsClosed W := by
      unfold W
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro _
      exact (cp i).isClosed.preimage
        (show Continuous (fun v : ℝ × ↥(Set.Icc (0:ℝ) 1) × ↥(face R j) =>
          v.2.2.val + (v.2.1.val*v.1) • (q j - q i)) by fun_prop)
    have eq : shift R = Prod.fst '' W := by
      ext t
      constructor
      · rintro ⟨u,hu,y,hy,hh⟩
        exact ⟨(t,⟨u,hu⟩,⟨y,hy⟩),hh,rfl⟩
      · rintro ⟨⟨t,⟨u,hu⟩,⟨y,hy⟩⟩,hh,rfl⟩
        exact ⟨u,hu,y,hy,hh⟩
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ cl
  have generate (t : ℝ) (ht : 0 < t) : ∃ R, ok R ∧ t ∈ shift R := by
    let w (i : Fin r) := if i=c then (1:ℝ) else t
    have hw (i) : 0 < w i := by unfold w; split <;> positivity
    obtain ⟨F,a,S,hs,ha,hS,hcard,dual⟩ := alternating_tverberg_contact_certificate hr p hp P
      hsp q hq w (fun i => (hw i).le) D b he hg
    let T := -∑ i, w i * (F i (q i) - a i)
    obtain ⟨hT,z,x,hx,hz,eq⟩ := dual
    change (∑ i, w i) ≤ T at hT
    have ht' (i) : 0 < T-w i := by
      have h := Finset.sum_pos (s := Finset.univ.erase i) (fun l _ => hw l)
        (show (Finset.univ.erase i).Nonempty by
          by_cases h : i=c
          · exact ⟨j,by simp [h,hj]⟩
          · exact ⟨c,by simp [Ne.symm h]⟩)
      have e := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
      linarith
    have wt : 1 ≤ T-t := by
      have h := Finset.single_le_sum (f:=w) (s:=Finset.univ.erase j)
        (fun l _ => (hw l).le) (show c ∈ _ by simp [Ne.symm hj])
      have e := Finset.add_sum_erase Finset.univ w (Finset.mem_univ j)
      rw [show w c=1 by simp [w]] at h
      rw [show w j=t by simp [w,hj]] at e
      linarith
    let R (i) := {k | P k i ∧ F i (p k) = a i}
    have roots (i) : F i (x i) = a i := by
      have h : (T-w i)*(F i (x i)-a i) = 0 := (eq i i).trans (sub_self _)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (ht' i).ne')
    have mem (i) : x i ∈ face R i := by
      let G := {u | a i ≤ F i u ∧ (F i u = a i → u ∈ face R i)}
      have cv : Convex ℝ G := by
        apply convex_iff_forall_pos.mpr
        rintro y ⟨ey,hy⟩ z ⟨ez,hz⟩ u v hu hv huv
        have h1 := mul_le_mul_of_nonneg_left ey hu.le
        have h2 := mul_le_mul_of_nonneg_left ez hv.le
        have h3 := congrArg (fun b : ℝ => b * a i) huv
        have ev : F i (u • y + v • z) = u * F i y + v * F i z := by simp
        refine ⟨by linarith,fun e => convex_convexHull ℝ _ (hy ?_) (hz ?_) hu.le hv.le huv⟩
        · exact le_antisymm (le_of_mul_le_mul_left (by linarith) hu) ey
        · exact le_antisymm (le_of_mul_le_mul_left (by linarith) hv) ez
      have h : x i ∈ G := by
        refine convexHull_min ?_ cv (hx i)
        rintro _ ⟨k,hk,rfl⟩
        exact ⟨ha k i hk,fun e => subset_convexHull ℝ _ ⟨k,⟨hk,e⟩,rfl⟩⟩
      exact h.2 (roots i)
    refine ⟨R,⟨F,a,S,fun _ => rfl,hs,ha,hS,hcard,?_⟩,
      (T-t)⁻¹,⟨by exact inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ wt⟩,
        x j,mem j,?_⟩
    · intro i
      refine ⟨x i,mem i,?_⟩
      intro l hli
      have other (k h) (e : h ≠ k) : a h ≤ F h (q k) := by
        refine convexHull_min (t := {u | a h ≤ F h u}) ?_
          (convex_halfSpace_ge (F h).toLinearMap.isLinear _) (hq k h e)
        rintro _ ⟨v,hv,rfl⟩
        exact ha v h hv
      have neg : F l (q l) < a l := by
        by_contra! h
        have hsum := Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => F i (q l)-a i)
          fun v _ => sub_nonneg.mpr (if e : v=l then e ▸ h else other l v e)
        linarith [hs (q l)]
      apply sub_neg.mp
      apply neg_of_mul_neg_right _ (ht' i).le
      rw [eq]
      exact sub_neg.mpr ((mul_neg_of_pos_of_neg (hw l) (sub_neg.mpr neg)).trans_le
        (mul_nonneg (hw i).le (sub_nonneg.mpr (other i l hli))))
    · intro i hi
      have h : t • q j + (T-t) • x j = t • q i + (T-t) • x i := by
        simpa only [show w i=t by simp [w,hi],show w j=t by simp [w,hj]]
          using (hz j).trans (hz i).symm
      have aux : t • (q j - q i) = (T-t) • (x i-x j) := by
        rw [smul_sub,smul_sub]
        exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))
      rw [mul_smul,aux,inv_smul_smul₀ (show T-t ≠ 0 by linarith),add_sub_cancel]
      exact mem i
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ R, ok R ∧ t ∈ shift R := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact generate t ht
  have hf := hevent.frequently
  obtain ⟨R,hR⟩ := frequently_exists.mp hf
  obtain ⟨_,⟨F,a,S,hR',hs,ha,hS,hcard,hneg⟩,_⟩ := hR.exists
  have h0 : (0:ℝ) ∈ shift R := (closed R).mem_of_frequently_of_tendsto
    (hR.mono fun _ h => h.2) (tendsto_id'.mpr nhdsWithin_le_nhds)
  obtain ⟨u,_,y,_,hy⟩ := h0
  refine ⟨F,a,S,y,hs,ha,hS,hcard,?_,?_⟩
  · intro i hi
    simpa [face,hR'] using hy i hi
  · intro i
    simpa [face,hR'] using hneg i
