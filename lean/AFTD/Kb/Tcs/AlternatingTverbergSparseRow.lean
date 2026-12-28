import AFTD.Prelude

/-!
# alternating_tverberg_sparse_row

Topic: combinatorics   Node: b83b3f28836b

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

In a row with strictly negative sum and at most two nonzero entries, some deficit exceeds the sum of all positive parts.
-/

set_option maxHeartbeats 1600000

/-- In a row with strictly negative sum and at most two nonzero entries, some deficit exceeds the sum of all positive parts. -/
theorem alternating_tverberg_sparse_row {r : ℕ} (hr : 2 ≤ r)
    (f : Fin r → ℝ) (h : (∑ i, f i) < 0) (S : Finset (Fin r))
    (hz : ∀ i ∈ S, f i = 0) (hc : r ≤ S.card + 2) :
    ∃ c, (∑ i, max (f i) 0) < -f c := by
  classical
  obtain ⟨c,hn⟩ : ∃ c, f c < 0 := by
    by_contra! h'
    exact h.not_ge (Finset.sum_nonneg fun i _ => h' i)
  have hnc : c ∉ S := fun h' => hn.ne (hz _ h')
  have small : ((Finset.univ \ S).erase c).card ≤ 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hnc⟩),
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,hj,hall⟩ : ∃ j, j ≠ c ∧ ∀ i, i ≠ c → i ≠ j → f i = 0 := by
    by_cases ne : ((Finset.univ \ S).erase c).Nonempty
    · obtain ⟨j,hj⟩ := ne
      refine ⟨j,(Finset.mem_erase.mp hj).1,fun i hi hij => hz i ?_⟩
      by_contra hi'
      exact hij ((Finset.card_le_one.mp small) i
        (Finset.mem_erase.mpr ⟨hi,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi'⟩⟩) j hj)
    · haveI : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
      obtain ⟨j,hj⟩ := exists_ne c
      refine ⟨j,hj,fun i hi _ => hz i ?_⟩
      by_contra hi'
      exact ne ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi'⟩⟩⟩
  have ee : ∑ i, f i = f c + f j := by
    rw [← Finset.sum_subset (Finset.subset_univ ({c,j} : Finset (Fin r))) (fun i _ hi => ?_)]
    · simp [hj.symm]
    · simp at hi
      exact hall i hi.1 hi.2
  refine ⟨c,?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ ({c,j} : Finset (Fin r))) (fun i _ hi => ?_)]
  · rw [ee] at h
    rw [Finset.sum_pair hj.symm,max_eq_right hn.le,zero_add,max_lt_iff]
    constructor <;> linarith
  · simp at hi
    simp [hall i hi.1 hi.2]
