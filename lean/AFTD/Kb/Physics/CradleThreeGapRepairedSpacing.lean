import AFTD.Prelude

/-!
# cradle_three_gap_repaired_spacing

Topic: classical_mechanics   Node: 0038057b7e06

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

When a real increment lies between 1.02 and 2.97 and both endpoints move by at most 1.002, an odd integral increment on the moved endpoints must be one or three. Bound the integer in 1+2j between zero and one.
-/

theorem cradle_three_gap_repaired_spacing {x y a b : ℝ} (hx : |a-x| ≤ 501/500)
    (hy : |b-y| ≤ 501/500) (lo : 102/100 ≤ y-x) (hi : y-x ≤ 297/100)
    (p : ∃ j : ℤ, b-a=1+2*(j:ℝ)) : b-a=1 ∨ b-a=3 := by
  rcases p with ⟨j, hj⟩
  rw [abs_le] at hx hy
  have h1 : (-1 : ℝ) < j := by linarith
  have h2 : (j : ℝ) < 2 := by linarith
  norm_cast at h1 h2
  have hj_cases : j = 0 ∨ j = 1 := by omega
  rcases hj_cases with rfl | rfl
  · left
    push_cast at hj
    linarith
  · right
    push_cast at hj
    linarith
