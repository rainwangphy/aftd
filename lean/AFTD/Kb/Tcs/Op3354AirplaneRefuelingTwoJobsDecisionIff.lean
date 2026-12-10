import AFTD.Prelude
import AFTD.Kb.Tcs.AirplaneRefuelingDecision
import AFTD.Kb.Tcs.AirplaneRefuelingSum

/-!
# op3354_airplane_refueling_two_jobs_decision_iff

Topic: np_completeness   Node: 501e005d7a74

Provenance: formalization of a published result. Source: arXiv:2612.10978 Sec. 2

For any positive integer processing times c : Fin 2 → ℕ+, weights v : Fin 2 → ℕ+, and rational threshold θ : ℚ on two jobs, airplane_refueling_decision c v θ holds if and only if θ ≤ max (airplane_refueling_sum c v (Equiv.refl (Fin 2))) (airplane_refueling_sum c v (Equiv.swap 0 1)).
-/

/-- Every permutation of `Fin 2` is either the identity or the transposition `(0 1)`. -/
private lemma op3354_airplane_refueling_two_jobs_decision_iff_perm_cases (π : Equiv.Perm (Fin 2)) :
    π = Equiv.refl (Fin 2) ∨ π = Equiv.swap 0 1 := by
  by_cases h : π 0 = 0
  · left
    refine Equiv.Perm.ext ?_
    intro x
    have h1 : π 1 = 1 := by
      have hne : π 1 ≠ 0 := by
        intro hc
        have hEq : π 1 = π 0 := by rw [hc, h]
        exact absurd (π.injective hEq) (by decide)
      revert hne
      generalize π 1 = y
      intro hne
      revert hne
      fin_cases y <;> simp
    fin_cases x
    · simpa using h
    · simpa using h1
  · right
    have h0 : π 0 = 1 := by
      revert h
      generalize π 0 = y
      intro h
      fin_cases y <;> simp_all
    refine Equiv.Perm.ext ?_
    intro x
    have h1 : π 1 = 0 := by
      have hne : π 1 ≠ 1 := by
        intro hc
        have hEq : π 1 = π 0 := by rw [hc, h0]
        exact absurd (π.injective hEq) (by decide)
      revert hne
      generalize π 1 = y
      intro hne
      revert hne
      fin_cases y <;> simp
    fin_cases x
    · simpa using h0
    · simpa using h1

/-- Decision problem equivalence for two jobs in airplane refueling. -/
theorem op3354_airplane_refueling_two_jobs_decision_iff (c v : Fin 2 → ℕ+) (θ : ℚ) :
    airplane_refueling_decision c v θ ↔
      θ ≤ max (airplane_refueling_sum c v (Equiv.refl (Fin 2))) (airplane_refueling_sum c v (Equiv.swap 0 1)) := by
  constructor
  · rintro ⟨π, hπ⟩
    rcases op3354_airplane_refueling_two_jobs_decision_iff_perm_cases π with h | h
    · rw [h] at hπ
      exact le_trans hπ (le_max_left _ _)
    · rw [h] at hπ
      exact le_trans hπ (le_max_right _ _)
  · intro h
    rcases le_total (airplane_refueling_sum c v (Equiv.refl (Fin 2)))
      (airplane_refueling_sum c v (Equiv.swap 0 1)) with hab | hab
    · exact ⟨Equiv.swap 0 1, h.trans (le_of_eq (max_eq_right hab))⟩
    · exact ⟨Equiv.refl (Fin 2), h.trans (le_of_eq (max_eq_left hab))⟩
