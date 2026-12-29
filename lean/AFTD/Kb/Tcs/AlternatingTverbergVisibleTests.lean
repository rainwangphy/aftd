import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergTestBasis

/-!
# alternating_tverberg_visible_tests

Topic: combinatorics   Node: 02d27ffeb8cf

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the insertion criterion on separated assignments.

Let r points of coordinate sum −1 have nonnegative off-diagonal entries. For each index take a test strictly negative at a fixed strictly negative vector of sum −1 and nonnegative on all the points except possibly that index. At every vector of sum −1 one of these tests is strictly negative.
-/

set_option maxHeartbeats 3000000

/-- Let r points of coordinate sum −1 have nonnegative off-diagonal entries. For each index take a test strictly negative at a fixed strictly negative vector of sum −1 and nonnegative on all the points except possibly that index. At every vector of sum −1 one of these tests is strictly negative. -/
theorem alternating_tverberg_visible_tests {r : ℕ} (hr : 1 ≤ r)
    (q : Fin r → Fin r → ℝ) (hs : ∀ i, ∑ j, q i j = -1)
    (hq : ∀ i j, j ≠ i → 0 ≤ q i j)
    (y : Fin r → ℝ) (hy : ∀ i, y i < 0) (hys : ∑ i, y i = -1)
    (H : Fin r → (Fin r → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (hn : ∀ i, H i y < b i) (hp : ∀ i j, j ≠ i → b i ≤ H i (q j))
    (x : Fin r → ℝ) (hx : ∑ i, x i = -1) :
    ∃ i, H i x < b i := by
  classical
  obtain ⟨span,pos⟩ := alternating_tverberg_test_basis q hs hq
  obtain ⟨u,hu⟩ := span y
  obtain ⟨v,hv⟩ := span x
  have hp' := pos u (by rw [hu]; exact hy)
  have mass (w : Fin r → ℝ) (z : Fin r → ℝ) (hw : (∑ j, w j • q j) = z)
      (hz : ∑ j, z j = -1) : ∑ j, w j = 1 := by
    rw [← hw] at hz
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hz
    rw [Finset.sum_comm] at hz
    simp_rw [← Finset.mul_sum,hs,mul_neg_one,Finset.sum_neg_distrib] at hz
    linarith
  have hu' := mass u y hu hys
  have hv' := mass v x hv hx
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => v j / u j) Finset.univ_nonempty
  let t := v i / u i
  have le (j : Fin r) : v j ≤ t*u j := (div_le_iff₀ (hp' j)).mp (hi j (Finset.mem_univ _))
  have eq : t*u i = v i := div_mul_cancel₀ _ (hp' i).ne'
  have ht : 0 < t := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => le j)
    rw [← Finset.mul_sum,hu',hv',mul_one] at h
    exact zero_lt_one.trans_le h
  have val (w : Fin r → ℝ) (z : Fin r → ℝ) (hw : (∑ j, w j • q j) = z)
      (hm : ∑ j, w j = 1) :
      H i z - b i = ∑ j, w j * (H i (q j) - b i) := by
    rw [← hw,map_sum]
    simp only [map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hm,one_mul]
  refine ⟨i,sub_neg.mp (lt_of_le_of_lt ?_ (mul_neg_of_pos_of_neg ht (sub_neg.mpr (hn i))))⟩
  rw [val v x hv hv',val u y hu hu',Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc]
  by_cases h : j = i
  · rw [h,eq]
  exact mul_le_mul_of_nonneg_right (le j) (sub_nonneg.mpr (hp i j h))
