import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# not_davenport_int_minimal_zero_sum_card_le

Topic: elementary_number_theory   Node: c0c9ad4d66d4

Provenance: original. Related work: refutes `davenport_int_minimal_zero_sum_card_le`

The statement `davenport_int_minimal_zero_sum_card_le` is false: At m=1 the minimal zero-sum multiset {−1,1} has length 2, exceeding 2m−1.
-/

theorem not_davenport_int_minimal_zero_sum_card_le : ¬ (∀ (m : ℕ) (hm : 1 ≤ m) (s : Multiset ℤ)
    (hmin : multiset_is_minimal_zero_sum s) (hbox : ∀ x ∈ s, x ∈ Finset.Icc (-(m:ℤ)) (m:ℤ)), s.card ≤ 2*m - 1) := by
  intro h
  let s : Multiset ℤ := {(-1 : ℤ), 1}
  have hmin : multiset_is_minimal_zero_sum s := by
    refine ⟨?_, ?_, ?_⟩
    · simp [s]
    · norm_num [s]
    · intro t ht htn hts
      by_contra hne
      have hc : t.card < 2 := by
        have hlt : t < s := lt_of_le_of_ne ht hne
        have := Multiset.card_lt_card hlt
        simpa [s] using this
      have hc0 : 0 < t.card := Multiset.card_pos.mpr htn
      have hc1 : t.card = 1 := by omega
      obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hc1
      have ha : a ∈ s := Multiset.mem_of_le ht (by simp)
      have ha' : a = -1 ∨ a = 1 := by simpa [s] using ha
      rcases ha' with rfl | rfl <;> norm_num at hts
  have hbox : ∀ z ∈ s, z ∈ Finset.Icc (-(1:ℤ)) (1:ℤ) := by
    intro z hz
    have hz' : z = -1 ∨ z = 1 := by simpa [s] using hz
    rcases hz' with rfl | rfl <;> norm_num
  have hbad := h 1 (by decide) s hmin hbox
  norm_num [s] at hbad
