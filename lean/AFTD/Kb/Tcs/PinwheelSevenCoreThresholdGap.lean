import AFTD.Prelude

/-!
# pinwheel_seven_core_threshold_gap

Topic: algorithms   Node: e8b2fd8e77a7

Provenance: helper lemma. Structural reduction for OP-2742.

For every k≥5, four times the difference between the conjectured k-period density and 14/15 exceeds the conjectured (k−2)-period density by at least 1/90.
-/

namespace PinwheelGap

noncomputable def C (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k - 1), 1 / ((2 : ℝ) ^ j + 1)) + 1 / (2 : ℝ) ^ (k - 1)

lemma increment (n : ℕ) :
    C (n+3) - C (n+2) = 1 / ((2 : ℝ)^(n+1) + 1) - 1 / (2 : ℝ)^(n+2) := by
  unfold C
  have h1 : n+3-1 = (n+1)+1 := by omega
  have h2 : n+2-1 = n+1 := by omega
  rw [h1,h2,Finset.sum_range_succ]
  have hpow : (2 : ℝ)^(n+2) = 2 * 2^(n+1) := by rw [pow_succ]; ring
  rw [hpow]
  have hp : (2 : ℝ)^(n+1) ≠ 0 := by positivity
  field_simp
  <;> ring

lemma increment_four_dominates (n : ℕ) :
    0 ≤ 4 * (C (n+6) - C (n+5)) - (C (n+4) - C (n+3)) := by
  have h1 : C (n+6) - C (n+5) = 1 / ((2 : ℝ)^(n+4) + 1) - 1 / (2 : ℝ)^(n+5) := by simpa [Nat.add_assoc] using increment (n+3)
  have h2 : C (n+4) - C (n+3) = 1 / ((2 : ℝ)^(n+2) + 1) - 1 / (2 : ℝ)^(n+3) := by simpa [Nat.add_assoc] using increment (n+1)
  have hpow1 : (2 : ℝ)^(n+4) = 4 * 2^(n+2) := by rw [show n+4 = (n+2)+2 by omega, pow_add]; norm_num; ring
  have hpow2 : (2 : ℝ)^(n+5) = 4 * 2^(n+3) := by rw [show n+5 = (n+3)+2 by omega, pow_add]; norm_num; ring
  have hp : 0 < (2 : ℝ)^(n+2) := by positivity
  have hp3 : 0 < (2 : ℝ)^(n+3) := by positivity
  have hp_le : 0 ≤ 4 / (4 * (2 : ℝ)^(n+2) + 1) - 1 / ((2 : ℝ)^(n+2) + 1) := by
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  rw [hpow1,hpow2] at h1
  have hcancel : (4 : ℝ) * (1/(4 * (2 : ℝ)^(n+3))) = 1 / (2 : ℝ)^(n+3) := by field_simp
  have hmain : 0 ≤ 4 * (C (n+6) - C (n+5)) - (C (n+4) - C (n+3)) := by
    rw [h1,h2]
    simp only [div_eq_mul_inv, one_mul] at hp_le hcancel ⊢
    linarith
  exact hmain

end PinwheelGap

theorem pinwheel_seven_core_threshold_gap (k : ℕ) (hk : 5 ≤ k) :
    (1 : ℝ)/90 ≤ 4 * ((∑ j ∈ Finset.range (k-1), 1 / ((2 : ℝ)^j+1)) + 1/(2 : ℝ)^(k-1) - 14/15) -
      ((∑ j ∈ Finset.range ((k-2)-1), 1 / ((2 : ℝ)^j+1)) + 1/(2 : ℝ)^((k-2)-1)) := by
  change (1 : ℝ)/90 ≤ 4 * (PinwheelGap.C k - 14/15) - PinwheelGap.C (k-2)
  obtain ⟨n,rfl⟩ : ∃ n, k = n+5 := ⟨k-5, by omega⟩
  induction n with
  | zero => norm_num [PinwheelGap.C, Finset.sum_range_succ]
  | succ n ih =>
    have ih' : (1 : ℝ)/90 ≤ 4 * (PinwheelGap.C (n+5) - 14/15) - PinwheelGap.C (n+3) := by
      simpa only [show n+5-2 = n+3 by omega] using ih (by omega)
    have h : (1 : ℝ)/90 ≤ 4 * (PinwheelGap.C (n+6) - 14/15) - PinwheelGap.C (n+4) := by
      have hstep := PinwheelGap.increment_four_dominates n
      linarith
    simpa only [Nat.succ_eq_add_one, show n+1+5 = n+6 by omega,
      show n+6-2 = n+4 by omega] using h
