import AFTD.Prelude
import AFTD.Kb.Tcs.DilateExpectedMinFract
import AFTD.Kb.Tcs.DilateExpectedMinFractSup
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# dilate_expected_min_fract_icc_le_sup

Topic: combinatorics   Node: db7a1a2801ec

Provenance: helper lemma. scout/2611-36835-improved-bounds-for-non-vanishing-transversals.md:717

For every natural number n ≥ 1, the expected minimum fractional part of the initial segment {1, ..., n} is bounded above by the supremum over all n-element subsets of positive natural numbers.
-/

lemma dilate_expected_min_fract_icc_le_sup_le_one (A : Finset ℕ) : dilate_expected_min_fract A ≤ 1 := by
  dsimp [dilate_expected_min_fract]
  split_ifs with h
  · have h_norm : ‖∫ θ in Set.Ico (0 : ℝ) 1, A.inf' h (fun a => Int.fract ((a : ℝ) * θ))‖ ≤ 1 := by
      have h_bound : ∀ θ ∈ Set.Ico (0 : ℝ) 1, ‖A.inf' h (fun a => Int.fract ((a : ℝ) * θ))‖ ≤ 1 := by
        intro θ _
        rw [Real.norm_eq_abs, abs_le]
        obtain ⟨a, ha⟩ := h
        constructor
        · have h1 : 0 ≤ A.inf' ⟨a, ha⟩ (fun a => Int.fract ((a : ℝ) * θ)) := by
            apply Finset.le_inf'
            intro b hb
            exact Int.fract_nonneg _
          linarith
        · have h2 : A.inf' ⟨a, ha⟩ (fun a => Int.fract ((a : ℝ) * θ)) ≤ Int.fract ((a : ℝ) * θ) :=
            Finset.inf'_le _ ha
          have h3 : Int.fract ((a : ℝ) * θ) < 1 := Int.fract_lt_one _
          linarith
      have h_vol_top : MeasureTheory.volume (Set.Ico (0 : ℝ) 1) < ⊤ := by
        rw [Real.volume_Ico]
        exact ENNReal.ofReal_lt_top
      have h_int_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const h_vol_top h_bound
      have h_vol_real : MeasureTheory.volume.real (Set.Ico (0 : ℝ) 1) = 1 := by
        have := @Real.volume_real_Ico_of_le 0 1 (by norm_num)
        linarith
      rw [h_vol_real, mul_one] at h_int_le
      exact h_int_le
    have h_le : (∫ θ in Set.Ico (0 : ℝ) 1, A.inf' h (fun a => Int.fract ((a : ℝ) * θ))) ≤
        ‖∫ θ in Set.Ico (0 : ℝ) 1, A.inf' h (fun a => Int.fract ((a : ℝ) * θ))‖ :=
      le_trans (le_abs_self _) (by rw [Real.norm_eq_abs])
    linarith
  · linarith

/-- The expected minimum fractional part of {1, ..., n} is at most the supremum over all n-element subsets of positive natural numbers. -/
theorem dilate_expected_min_fract_icc_le_sup (n : ℕ) (hn : 1 ≤ n) : dilate_expected_min_fract (Finset.Icc 1 n) ≤ dilate_expected_min_fract_sup n := by
  dsimp [dilate_expected_min_fract_sup]
  apply le_csSup
  · use 1
    rintro x ⟨A, _, _, rfl⟩
    exact dilate_expected_min_fract_icc_le_sup_le_one A
  · refine ⟨Finset.Icc 1 n, ?_, ?_, rfl⟩
    · rw [Nat.card_Icc]
      omega
    · intro a ha
      rw [Finset.mem_Icc] at ha
      omega
