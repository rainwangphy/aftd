import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergSeparateShifts

/-!
# alternating_tverberg_contact_duality

Topic: combinatorics   Node: ac79b69f6478

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Let affine tests sum to −1 and be nonnegative on their respective compact convex sets. If they minimize the weighted deficit T at specified points qᵢ and T ≥ wᵢ for each weight, the sets wᵢqᵢ+(T−wᵢ)Kᵢ meet at one point. The individual test values at the chosen preimages satisfy the complementary equalities.
-/

set_option maxHeartbeats 2800000

/-- Let affine tests sum to −1 and be nonnegative on their respective compact convex sets. If they minimize the weighted deficit T at specified points qᵢ and T ≥ wᵢ for each weight, the sets wᵢqᵢ+(T−wᵢ)Kᵢ meet at one point. The individual test values at the chosen preimages satisfy the complementary equalities. -/
theorem alternating_tverberg_contact_duality {d r : ℕ} (hr : 2 ≤ r)
    (K : Fin r → Set (Fin d → ℝ)) (q : Fin r → Fin d → ℝ) (w : Fin r → ℝ) (T : ℝ)
    (hne : ∀ i, (K i).Nonempty) (hcv : ∀ i, Convex ℝ (K i)) (hcomp : ∀ i, IsCompact (K i))
    (ht : ∀ i, w i ≤ T) (F : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (hs : ∀ x, (∑ i, (F i x - b i)) = -1) (hp : ∀ i, ∀ x ∈ K i, b i ≤ F i x)
    (he : T = -∑ i, w i * (F i (q i) - b i))
    (opt : ∀ (G : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ),
      (∀ x, (∑ i, (G i x - c i)) = -1) → (∀ i, ∀ x ∈ K i, c i ≤ G i x) →
      T ≤ -∑ i, w i * (G i (q i) - c i)) :
    ∃ (z : Fin d → ℝ) (x : Fin r → Fin d → ℝ), (∀ i, x i ∈ K i) ∧
      (∀ i, w i • q i + (T-w i) • x i = z) ∧
      (∀ i l, (T-w i)*(F l (x i) - b l) =
        w l*(F l (q l) - b l) - w i*(F l (q i) - b l)) := by
  classical
  have common : ∃ z : Fin d → ℝ, ∀ i, ∃ x ∈ K i, w i • q i + (T-w i) • x = z := by
    by_contra h
    obtain ⟨G,hg,high⟩ := alternating_tverberg_separate_shifts hr K q w T hcv hcomp h
    choose y hy hmin using fun i => (hcomp i).exists_isMinOn (hne i) (G i).continuous.continuousOn
    let c (i) := G i (y i)
    let B := ∑ i, c i
    let t := 1/(|B|+1)
    have ht' : 0 < t := by unfold t; positivity
    have hB : 0 < 1-t*B := by
      have h1 : t*(|B|+1) = 1 := div_mul_cancel₀ _ (by positivity : |B|+1 ≠ 0)
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self B) ht'.le]
    let A (i) := (1-t*B) • F i + t • G i
    let a (i) := (1-t*B) * b i + t * c i
    have ev (i) (x) : A i x - a i = (1-t*B)*(F i x - b i) + t*(G i x - c i) := by
      simp only [A,a,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    have es (x) : (∑ i, (A i x - a i)) = -1 := by
      simp_rw [ev]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hs,
        Finset.sum_sub_distrib,hg]
      change (1-t*B)*(-1) + t*(0-B) = -1
      ring
    have ap (i) (x) (hx : x ∈ K i) : a i ≤ A i x := by
      rw [← sub_nonneg,ev]
      exact add_nonneg (mul_nonneg hB.le (sub_nonneg.mpr (hp i x hx)))
        (mul_nonneg ht'.le (sub_nonneg.mpr (hmin i hx)))
    have bad := opt A a es ap
    have total : ∑ i, w i * (A i (q i) - a i) =
        (1-t*B) * (∑ i, w i*(F i (q i) - b i)) + t * ∑ i, w i*(G i (q i)-c i) := by
      rw [Finset.mul_sum,Finset.mul_sum (a := t) (f := fun i => w i*(G i (q i)-c i)),← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [ev]; ring
    have cost : 0 < (∑ i, w i*(G i (q i)-c i)) + T*B := by
      convert high y hy using 1
      unfold B
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold c
      ring
    rw [total,show (∑ i, w i * (F i (q i) - b i)) = -T by linarith] at bad
    linarith only [bad,mul_pos ht' cost]
  obtain ⟨z,hz⟩ := common
  choose x hx eq using hz
  have val (i l) : F l z - T*b l =
      w i*(F l (q i) - b l)+(T-w i)*(F l (x i) - b l) := by
    rw [← eq i,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  have total : (∑ i, (F i z - T*b i)) = -T := by
    have h0 := hs 0
    simp only [map_zero,zero_sub,Finset.sum_neg_distrib] at h0
    have h1 := hs z
    rw [Finset.sum_sub_distrib] at h1
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    have hb : ∑ i, b i = 1 := by linarith
    rw [hb] at h1 ⊢
    linarith
  have diag (l) : F l z - T*b l = w l*(F l (q l) - b l) := by
    have lower (i) (_ : i ∈ (Finset.univ : Finset (Fin r))) :
        w i*(F i (q i) - b i) ≤ F i z - T*b i := by
      rw [val i i]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (ht i))
        (sub_nonneg.mpr (hp i _ (hx i))))
    by_contra ne
    have hlt := Finset.sum_lt_sum lower ⟨l,Finset.mem_univ _,lt_of_le_of_ne
      (lower l (Finset.mem_univ _)) (Ne.symm ne)⟩
    linarith
  refine ⟨z,x,hx,eq,?_⟩
  intro i l
  linarith only [diag l,val i l]
