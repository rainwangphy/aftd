import AFTD.Prelude

/-!
# qubit_four_rotation_discriminant

Topic: quantum   Node: c0581098186d

Provenance: helper lemma. Rotation of a maximal eigenvector toward a minimal eigenvector in the dimension-four approach to OP-3544. See IN-1947.

For nonnegative real s and 0 ≤ d ≤ r, if t d ≤ s + r t² for every nonnegative real t then d² ≤ 4 s r.
-/

theorem qubit_four_rotation_discriminant (s r d : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hdr : d ≤ r)
    (h : ∀ t : ℝ, 0 ≤ t → t * d ≤ s + r * t^2) :
    d^2 ≤ 4 * s * r := by
  rcases eq_or_lt_of_le (hd.trans hdr) with hr_zero | hr_pos
  · have : d = 0 := by linarith
    subst this
    simp
    positivity
  · have hr_ne : r ≠ 0 := hr_pos.ne'
    have ht : 0 ≤ d / (2 * r) := by positivity
    have ht_spec := h (d / (2 * r)) ht
    have h1 : d / (2 * r) * d - r * (d / (2 * r)) ^ 2 = d^2 / (4 * r) := by
      field_simp
      ring
    have h2 : d^2 / (4 * r) ≤ s := by
      linarith
    have h3 : d^2 ≤ s * (4 * r) := by
      exact (div_le_iff₀ (by positivity)).mp h2
    linarith
