import AFTD.Prelude

/-!
# cradle_cosine_square_prefix

Topic: classical_mechanics   Node: 6298f68febf3

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For any natural r and real t, twice sin(2t) times the sum of cos²((2i+1)t) for i from zero through r−1 equals r sin(2t)+sin(4rt)/2.
-/

lemma cradle_cosine_square_prefix_step (r : ℕ) (t : ℝ) :
    2 * Real.sin (2 * t) * Real.cos ((2 * (r : ℝ) + 1) * t) ^ 2 =
      Real.sin (2 * t) + Real.sin (4 * ((r : ℝ) + 1) * t) / 2 - Real.sin (4 * (r : ℝ) * t) / 2 := by
  open Real in
  have h1 : 2 * cos ((2 * (r : ℝ) + 1) * t) ^ 2 = cos (2 * ((2 * (r : ℝ) + 1) * t)) + 1 := by
    have := cos_two_mul ((2 * (r : ℝ) + 1) * t)
    linarith
  open Real in
  have h2 : sin (2 * ((2 * (r : ℝ) + 1) * t) + 2 * t) - sin (2 * ((2 * (r : ℝ) + 1) * t) - 2 * t) =
      2 * cos (2 * ((2 * (r : ℝ) + 1) * t)) * sin (2 * t) := by
    rw [sin_add, sin_sub]
    ring
  have h3 : 2 * ((2 * (r : ℝ) + 1) * t) + 2 * t = 4 * ((r : ℝ) + 1) * t := by ring
  have h4 : 2 * ((2 * (r : ℝ) + 1) * t) - 2 * t = 4 * (r : ℝ) * t := by ring
  rw [h3, h4] at h2
  calc
    2 * Real.sin (2 * t) * Real.cos ((2 * (r : ℝ) + 1) * t) ^ 2
      = Real.sin (2 * t) * (2 * Real.cos ((2 * (r : ℝ) + 1) * t) ^ 2) := by ring
    _ = Real.sin (2 * t) * (Real.cos (2 * ((2 * (r : ℝ) + 1) * t)) + 1) := by rw [h1]
    _ = Real.sin (2 * t) + Real.cos (2 * ((2 * (r : ℝ) + 1) * t)) * Real.sin (2 * t) := by ring
    _ = Real.sin (2 * t) + (2 * Real.cos (2 * ((2 * (r : ℝ) + 1) * t)) * Real.sin (2 * t)) / 2 := by ring
    _ = Real.sin (2 * t) + (Real.sin (4 * ((r : ℝ) + 1) * t) - Real.sin (4 * (r : ℝ) * t)) / 2 := by rw [← h2]
    _ = Real.sin (2 * t) + Real.sin (4 * ((r : ℝ) + 1) * t) / 2 - Real.sin (4 * (r : ℝ) * t) / 2 := by ring

theorem cradle_cosine_square_prefix (r : ℕ) (t : ℝ) :
    2*Real.sin (2*t)*(∑ i ∈ Finset.range r, Real.cos ((2*(i:ℝ)+1)*t)^2) =
      r*Real.sin (2*t)+Real.sin (4*r*t)/2 := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih, cradle_cosine_square_prefix_step]
    push_cast
    ring
