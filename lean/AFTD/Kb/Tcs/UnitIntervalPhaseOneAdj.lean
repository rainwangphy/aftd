import AFTD.Prelude

/-!
# unit_interval_phase_one_adj

Topic: online_algorithms   Node: 7097aae28a12

Provenance: helper lemma. arXiv:2612.41520 Section 3

For any integer column u and any offset δ in [1/8, 1/4], the distance between 3/2 and (u : ℝ) + δ is at most 1 if and only if u = 1 or u = 2.
-/

/-- Points at 3/2 in Phase 1 intersect column u with offset in [1/8, 1/4] if and only if u = 1 or u = 2. -/
theorem unit_interval_phase_one_adj (u : ℤ) (δ : ℝ)
    (hδ : 1 / 8 ≤ δ ∧ δ ≤ 1 / 4) :
    |(3 / 2 : ℝ) - ((u : ℝ) + δ)| ≤ 1 ↔ u = 1 ∨ u = 2 := by
  constructor
  · intro h
    rw [abs_le] at h
    obtain ⟨h1, h2⟩ := h
    have hu1 : (u : ℝ) < 3 := by linarith
    have hu2 : (0 : ℝ) < (u : ℝ) := by linarith
    norm_cast at hu1 hu2
    omega
  · rintro (rfl | rfl)
    · rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
