import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelDelta
import AFTD.Kb.Tcs.PinwheelCovers
import AFTD.Kb.Tcs.PinwheelDeltaThreeStrictInequality

/-!
# pinwheel_delta_three_eq

Topic: combinatorics   Node: f1dd3f46365b

Provenance: formalization of a published result. Source: arXiv:2612.45509 Remark 5.1

The supremum pinwheel_delta 3 of densities of finite positive integer instances that cannot cover 3 consecutive slots equals 2 / 3.
-/

def pinwheel_delta_three_eq_a33 : Fin 2 → ℕ := fun _ => 3

lemma pinwheel_delta_three_eq_a33_pos (i : Fin 2) : 0 < pinwheel_delta_three_eq_a33 i :=
  Nat.zero_lt_succ 2

lemma pinwheel_delta_three_eq_not_covers : ¬ pinwheel_covers pinwheel_delta_three_eq_a33 3 := by
  intro ⟨f, hf⟩
  have hcases : f 0 = f 1 ∨ f 0 = f 2 ∨ f 1 = f 2 := by
    revert f
    decide
  rcases hcases with h | h | h
  · have h_le := hf 0 1 (by decide) h
    change 3 ≤ 1 - 0 at h_le
    omega
  · have h_le := hf 0 2 (by decide) h
    change 3 ≤ 2 - 0 at h_le
    omega
  · have h_le := hf 1 2 (by decide) h
    change 3 ≤ 2 - 1 at h_le
    omega

lemma pinwheel_delta_three_eq_sum : ∑ i : Fin 2, (1 : ℝ) / pinwheel_delta_three_eq_a33 i = 2 / 3 := by
  simp [pinwheel_delta_three_eq_a33]
  ring

/-- The supremum of densities of instances that cannot cover 3 consecutive slots is 2/3. -/
theorem pinwheel_delta_three_eq :
    pinwheel_delta 3 = 2 / 3 := by
  apply le_antisymm
  · exact pinwheel_delta_three_strict_inequality_delta_le_two_thirds
  · rw [pinwheel_delta]
    have hbdd : BddAbove { D : ℝ | ∃ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) ∧ ¬ pinwheel_covers a 3 ∧ D = ∑ i, (1 : ℝ) / a i } := by
      use 2 / 3
      rintro D ⟨m, a, hpos, hfail, rfl⟩
      exact pinwheel_delta_three_strict_inequality_density_le_two_thirds a hpos hfail
    have hmem : (2 : ℝ) / 3 ∈ { D : ℝ | ∃ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) ∧ ¬ pinwheel_covers a 3 ∧ D = ∑ i, (1 : ℝ) / a i } := by
      refine ⟨2, pinwheel_delta_three_eq_a33, pinwheel_delta_three_eq_a33_pos, pinwheel_delta_three_eq_not_covers, ?_⟩
      exact pinwheel_delta_three_eq_sum.symm
    exact le_csSup hbdd hmem
