import AFTD.Prelude

/-!
# alternating_tverberg_step

Topic: combinatorics   Node: 3bcc1c77d3b5

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

From a finite nonnegative vector, a direction nonnegative at its zeros and strictly negative somewhere admits a first positive step to a new zero, retaining nonnegativity.
-/

set_option maxHeartbeats 2800000

/-- From a finite nonnegative vector, a direction nonnegative at its zeros and strictly negative somewhere admits a first positive step to a new zero, retaining nonnegativity. -/
theorem alternating_tverberg_step {ι : Type} (S : Finset ι)
    (v g : ι → ℝ) (hv : ∀ j ∈ S, 0 ≤ v j)
    (hz : ∀ j ∈ S, v j = 0 → 0 ≤ g j)
    (hn : ∃ j ∈ S, g j < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ j ∈ S, 0 ≤ v j + t*g j) ∧
      ∃ j ∈ S, 0 < v j ∧ v j + t*g j = 0 := by
  classical
  let B := S.filter fun j => g j < 0
  have ne : B.Nonempty := by
    obtain ⟨j,hj,h⟩ := hn
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩⟩
  obtain ⟨j,hj,hmin⟩ := B.exists_min_image (fun j => v j / -g j) ne
  obtain ⟨hj',hneg⟩ := Finset.mem_filter.mp hj
  have hpos : 0 < v j := (hv j hj').lt_of_ne (fun h => hneg.not_ge (hz j hj' h.symm))
  have ht := div_pos hpos (neg_pos.mpr hneg)
  refine ⟨_,ht,?_,j,hj',hpos,?_⟩
  · intro i hi
    by_cases h : g i < 0
    · have aux := (le_div_iff₀ (neg_pos.mpr h)).mp
        (hmin i (Finset.mem_filter.mpr ⟨hi,h⟩))
      rw [mul_neg] at aux
      linarith
    · exact add_nonneg (hv i hi) (mul_nonneg ht.le (not_lt.mp h))
  · have aux := div_mul_cancel₀ (v j) (neg_pos.mpr hneg).ne'
    rw [mul_neg] at aux
    linarith
