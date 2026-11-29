import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op874_mixed_boolean_cycle_has_two_crossings

Topic: combinatorics   Node: 87bed9229445

Provenance: helper lemma. Finite mixed-cycle step for OP-874, https://arxiv.org/abs/2610.41950, Section 2.

A nonconstant cyclic Boolean word has at least two transitions.
-/

theorem op874_mixed_boolean_cycle_has_two_crossings
    (n : ℕ) [NeZero n] (b : Fin n → Bool)
    (hmixed : ∃ i j, b i ≠ b j) :
    ∃ i j, i ≠ j ∧ b i ≠ b (i+1) ∧ b j ≠ b (j+1) := by
  classical
  let a : Bool := b 0
  let S : Finset (Fin n) := Finset.univ.filter (fun i => b i ≠ a)
  have hS : S.Nonempty := by
    rcases hmixed with ⟨i, j, hij⟩
    by_cases hi : b i = a
    · refine ⟨j, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hja
      exact hij (by rw [hi, hja])
    · exact ⟨i, by simp [S, hi]⟩
  have h0not : (0 : Fin n) ∉ S := by
    simp [S, a]
  let m : Fin n := S.min' hS
  let M : Fin n := S.max' hS
  have hm_mem : m ∈ S := Finset.min'_mem S hS
  have hM_mem : M ∈ S := Finset.max'_mem S hS
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    exact h0not (by simpa [hm0] using hm_mem)
  have fin_sub_one_lt : ∀ (y : Fin n), y ≠ 0 → y - 1 < y := by
    intro y hy
    rw [Fin.lt_def, Fin.val_sub_one_of_ne_zero hy]
    have hypos : 0 < (y : ℕ) := Fin.pos_iff_ne_zero.mpr hy
    omega
  have hpred_not : m - 1 ∉ S := by
    intro hcon
    have hle : m ≤ m - 1 := Finset.min'_le S (m - 1) hcon
    exact not_lt_of_ge hle (fin_sub_one_lt m hm_ne_zero)
  have hpred_eq : b (m - 1) = a := by
    by_contra hne
    exact hpred_not (by simp [S, hne])
  have hMsuc_not : M + 1 ∉ S := by
    intro hcon
    have hy_ne_zero : M + 1 ≠ 0 := by
      intro hzero
      exact h0not (by simpa [hzero] using hcon)
    have hM_lt_suc : M < M + 1 := by
      have hlt : (M + 1) - 1 < M + 1 := fin_sub_one_lt (M + 1) hy_ne_zero
      simpa [add_sub_cancel_right] using hlt
    have hle : M + 1 ≤ M := Finset.le_max' S (M + 1) hcon
    exact not_lt_of_ge hle hM_lt_suc
  have hMsuc_eq : b (M + 1) = a := by
    by_contra hne
    exact hMsuc_not (by simp [S, hne])
  have hmne : b m ≠ a := (Finset.mem_filter.mp hm_mem).2
  have hMne : b M ≠ a := (Finset.mem_filter.mp hM_mem).2
  refine ⟨m - 1, M, ?_, ?_, ?_⟩
  · intro heq
    have hle : m ≤ M := Finset.le_max' S m hm_mem
    rw [← heq] at hle
    exact not_lt_of_ge hle (fin_sub_one_lt m hm_ne_zero)
  · rw [sub_add_cancel m 1, hpred_eq]
    exact hmne.symm
  · rw [hMsuc_eq]
    exact hMne
