import AFTD.Prelude

/-!
# cradle_kernel_normalization

Topic: classical_mechanics   Node: ba02a96b63bc

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

If a positive squared norm a changes to b by at most 5e times a and the normalizing value u differs from one by at most 4e, for 0 ≤ e ≤ 1/100, then u is positive and a and b/u² are within a mutual factor 1+40e.
-/

theorem cradle_kernel_normalization {a b u e : ℝ} (ha : 0 < a) (he : 0 ≤ e)
    (hu : e ≤ 1/100) (h : |u - 1| ≤ 4*e) (k : |b - a| ≤ 5*e*a) :
    0 < u ∧ a ≤ (1+40*e)*(b/u^2) ∧ b/u^2 ≤ (1+40*e)*a := by
  have h_low : -(4*e) ≤ u - 1 := (abs_le.mp h).1
  have h_high : u - 1 ≤ 4*e := (abs_le.mp h).2
  have hu_pos : 0 < u := by linarith
  have hu_sq_low : 1 - 9*e ≤ u^2 := by nlinarith
  have hu_sq_high : u^2 ≤ 1 + 9*e := by nlinarith
  have hk_low : -(5*e*a) ≤ b - a := (abs_le.mp k).1
  have hk_high : b - a ≤ 5*e*a := (abs_le.mp k).2
  have hb_low : a*(1 - 5*e) ≤ b := by nlinarith
  have hb_high : b ≤ a*(1 + 5*e) := by nlinarith
  have hu_sq_pos : 0 < u^2 := by positivity
  refine ⟨hu_pos, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ hu_sq_pos]
    nlinarith
  · rw [div_le_iff₀ hu_sq_pos]
    nlinarith
