import AFTD.Prelude

/-!
# f2_vec_char_sum_eq_zero_of_ne_zero

Topic: algebraic_complexity   Node: 8f50914fed60

Provenance: helper lemma. arXiv:2612.14642 Lemma 1 proof

For any nonzero vector w : Fin n → ZMod 2, the character sum ∑ v : Fin n → ZMod 2, (-1 : ℚ) ^ (dotProduct v w).val vanishes.
-/

open Matrix in
/-- Additive character sum of a nonzero vector over (F2)^n vanishes. -/
theorem f2_vec_char_sum_eq_zero_of_ne_zero (n : ℕ)
    (w : Fin n → ZMod 2) (hw : w ≠ 0) :
    ∑ v : Fin n → ZMod 2, (-1 : ℚ) ^ (dotProduct v w).val = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hwi : w i = 1 := by
    have hval : (w i).val ≠ 0 := (ZMod.val_ne_zero _).mpr hi
    have hlt : (w i).val < 2 := ZMod.val_lt _
    have hone : (w i).val = 1 := by omega
    exact (ZMod.val_eq_one (by norm_num) _).mp hone
  set δ : Fin n → ZMod 2 := Pi.single i 1 with hδ
  have hdot : ∀ v : Fin n → ZMod 2, dotProduct (v + δ) w = dotProduct v w + 1 := by
    intro v
    rw [add_dotProduct]
    congr 1
    rw [hδ]
    simp only [dotProduct]
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_eq_same, hwi]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi_not
      simp at hi_not
  have hsign : ∀ a : ZMod 2, (-1 : ℚ) ^ (a + 1).val = - ((-1 : ℚ) ^ a.val) := by
    intro a
    fin_cases a <;> decide
  have heq : ∑ v : Fin n → ZMod 2, (-1 : ℚ) ^ (dotProduct (v + δ) w).val
      = ∑ v : Fin n → ZMod 2, (-1 : ℚ) ^ (dotProduct v w).val := by
    have h := Equiv.sum_comp (Equiv.addRight δ)
      (fun v : Fin n → ZMod 2 => (-1 : ℚ) ^ (dotProduct v w).val)
    simpa [Equiv.coe_addRight] using h
  have hneg : ∑ v : Fin n → ZMod 2, (-1 : ℚ) ^ (dotProduct (v + δ) w).val
      = - ∑ v : Fin n → ZMod 2, (-1 : ℚ) ^ (dotProduct v w).val := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [hdot v, hsign]
  have hS : ∑ v : Fin n → ZMod 2, (-1 : ℚ) ^ (dotProduct v w).val
      = - ∑ v : Fin n → ZMod 2, (-1 : ℚ) ^ (dotProduct v w).val :=
    heq.symm.trans hneg
  linarith [hS]
