import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergTestCoordinates

/-!
# alternating_tverberg_visible_flip

Topic: combinatorics   Node: b5840d70d73b

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the insertion criterion on separated assignments.

If a supporting form for one color is negative at a point where all d+1 tests of sum −1 are nonpositive, and it passes the required witnesses, one can replace just that test and restore the sum by positive rescalings.
-/

set_option maxHeartbeats 3000000

/-- If a supporting form for one color is negative at a point where all d+1 tests of sum −1 are nonpositive, and it passes the required witnesses, one can replace just that test and restore the sum by positive rescalings. -/
theorem alternating_tverberg_visible_flip {d : ℕ}
    (L : Fin (d+1) → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin (d+1) → ℝ)
    (hs : ∀ x, (∑ i, (L i x - b i)) = -1)
    (q : Fin (d+1) → Fin d → ℝ) (hq : ∀ i j, j ≠ i → b j ≤ L j (q i))
    (y : Fin d → ℝ) (hy : ∀ i, L i y ≤ b i)
    (c : Fin (d+1)) (G : (Fin d → ℝ) →L[ℝ] ℝ) (u : ℝ)
    (hG : ∀ i, i ≠ c → u ≤ G (q i)) (hneg : G y < u) :
    ∃ w : Fin (d+1) → ℝ, (∀ i, 0 < w i) ∧
      ∀ x, (∑ i, w i * (if i = c then G x - u else L i x - b i)) = -1 := by
  classical
  obtain ⟨a,ha⟩ := alternating_tverberg_test_coordinates L b hs q hq G u
  have max_unique (i : Fin (d+1)) (hi : ∀ j, a j ≤ a i) : 0 < a i ∧ i = c := by
    have hpos : 0 < a i := by
      by_contra! h
      have hle : 0 ≤ ∑ j, a j * (L j y - b j) :=
        Finset.sum_nonneg fun j _ => mul_nonneg_of_nonpos_of_nonpos ((hi j).trans h)
          (sub_nonpos.mpr (hy j))
      rw [ha] at hle
      exact hneg.not_ge (sub_nonneg.mp hle)
    refine ⟨hpos,?_⟩
    by_contra ne
    have hle : (∑ j, a j * (L j (q i) - b j)) ≤
        ∑ j, a i * (L j (q i) - b j) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hji : j = i
      · rw [hji]
      exact mul_le_mul_of_nonneg_right (hi j) (sub_nonneg.mpr (hq i j hji))
    rw [ha,← Finset.mul_sum,hs] at hle
    linarith [hG i ne]
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
  obtain ⟨hc,ec⟩ := max_unique i (fun j => hi j (Finset.mem_univ _))
  subst c
  let w (j : Fin (d+1)) := if j = i then (a i)⁻¹ else 1 - (a i)⁻¹ * a j
  refine ⟨w,?_,?_⟩
  · intro j
    unfold w
    split
    · exact inv_pos.mpr hc
    next h =>
      have hj : a j < a i := (hi j (Finset.mem_univ _)).lt_of_ne (by
        intro eq
        exact h (max_unique j (fun k => (hi k (Finset.mem_univ _)).trans_eq eq.symm)).2)
      exact sub_pos.mpr ((inv_mul_lt_iff₀ hc).mpr (by simpa using hj))
  · intro x
    have val (j : Fin (d+1)) :
        w j * (if j = i then G x - u else L j x - b j) =
        (L j x - b j) - (a i)⁻¹ * (a j * (L j x - b j)) +
          (if j = i then (a i)⁻¹ * (G x - u) else 0) := by
      by_cases e : j = i
      · subst j
        simp only [w,if_true,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul,sub_self,zero_add]
      simp only [w,if_neg e]
      ring
    simp_rw [val]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hs,← Finset.mul_sum,ha]
    simp
