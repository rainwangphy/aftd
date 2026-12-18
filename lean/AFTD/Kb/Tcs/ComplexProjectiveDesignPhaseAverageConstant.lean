import AFTD.Prelude
import AFTD.Kb.Tcs.PhaseAveragedPowerDistance
import AFTD.Kb.Tcs.IsComplexProjectiveMomentDesign

/-!
# complex_projective_design_phase_average_constant

Topic: combinatorics   Node: 36daab257abd

Provenance: original. Related work: arXiv:quant-ph/0604049 Eq. (4); arXiv:1104.4692

For natural d, p, N with d >= 2, p >= 2, and N > 0, let v be a complex projective (p / 2)-design on Fin N (satisfying is_complex_projective_moment_design (p / 2) v). For any positive radii r and R, the sum over i of phase_averaged_power_distance p R u (r • v i) is constant for all unit vectors u.
-/

open Finset

noncomputable def complex_projective_design_phase_average_constant_c_term (p : ℕ) (R r : ℝ) (j : ℕ) : ℝ :=
  ↑(p.choose (2 * j)) * ↑((2 * j).choose j) * (R ^ 2 + r ^ 2) ^ (p - 2 * j) * R ^ (2 * j) * r ^ (2 * j)

noncomputable def complex_projective_design_phase_average_constant_s_term (d N j : ℕ) : ℝ :=
  if j = 0 then (N : ℝ) else (N : ℝ) / ↑((d + j - 1).choose j)

noncomputable def complex_projective_design_phase_average_constant_c_val (d p N : ℕ) (r R : ℝ) : ℝ :=
  ∑ j ∈ range (p / 2 + 1),
    complex_projective_design_phase_average_constant_c_term p R r j *
    complex_projective_design_phase_average_constant_s_term d N j

lemma complex_projective_design_phase_average_constant_helper_norm_inner
    {d : ℕ} (u w : EuclideanSpace ℂ (Fin d)) (r : ℝ) (hr : 0 ≤ r) (j : ℕ) :
    ‖inner ℂ u (r • w)‖ ^ (2 * j) = r ^ (2 * j) * ‖inner ℂ u w‖ ^ (2 * j) := by
  have h1 : (r • w : EuclideanSpace ℂ (Fin d)) = (r : ℂ) • w := by
    ext i; simp
  have h2 : inner ℂ u (r • w) = (r : ℂ) * inner ℂ u w := by
    rw [h1, inner_smul_right]
  have h3 : ‖inner ℂ u (r • w)‖ = r * ‖inner ℂ u w‖ := by
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  rw [h3, mul_pow]

lemma complex_projective_design_phase_average_constant_helper_norm_sq
    {d : ℕ} (w : EuclideanSpace ℂ (Fin d)) (r : ℝ) (hr : 0 ≤ r) (hw : ‖w‖ = 1) :
    ‖r • w‖ ^ 2 = r ^ 2 := by
  have : ‖r • w‖ = r := by
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hr]
  rw [this]

lemma complex_projective_design_phase_average_constant_dist_eq
    {d : ℕ} (p : ℕ) (R r : ℝ) (hr : 0 ≤ r)
    (u w : EuclideanSpace ℂ (Fin d)) (hw : ‖w‖ = 1) :
    phase_averaged_power_distance p R u (r • w) =
      ∑ j ∈ range (p / 2 + 1),
        complex_projective_design_phase_average_constant_c_term p R r j * ‖inner ℂ u w‖ ^ (2 * j) := by
  dsimp [phase_averaged_power_distance, complex_projective_design_phase_average_constant_c_term]
  apply sum_congr rfl
  intro j hj
  rw [complex_projective_design_phase_average_constant_helper_norm_sq w r hr hw,
      complex_projective_design_phase_average_constant_helper_norm_inner u w r hr j]
  ring

lemma complex_projective_design_phase_average_constant_sum_dist_eq
    {d N : ℕ} (p : ℕ) (R r : ℝ) (hr : 0 ≤ r)
    (u : EuclideanSpace ℂ (Fin d)) (v : Fin N → EuclideanSpace ℂ (Fin d)) (hv : ∀ i, ‖v i‖ = 1) :
    (∑ i : Fin N, phase_averaged_power_distance p R u (r • v i)) =
      ∑ j ∈ range (p / 2 + 1),
        complex_projective_design_phase_average_constant_c_term p R r j *
        ∑ i : Fin N, ‖inner ℂ u (v i)‖ ^ (2 * j) := by
  simp_rw [complex_projective_design_phase_average_constant_dist_eq p R r hr u (v _) (hv _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]

lemma complex_projective_design_phase_average_constant_sum_inner_pow_eq
    {d N p : ℕ} (v : Fin N → EuclideanSpace ℂ (Fin d))
    (hdes : is_complex_projective_moment_design (p / 2) v)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖ = 1)
    (j : ℕ) (hj : j ∈ range (p / 2 + 1)) :
    (∑ i : Fin N, ‖inner ℂ u (v i)‖ ^ (2 * j)) =
      complex_projective_design_phase_average_constant_s_term d N j := by
  dsimp [complex_projective_design_phase_average_constant_s_term]
  split_ifs with hj0
  · subst hj0
    simp
  · rw [mem_range] at hj
    have h1 : 1 ≤ j := by omega
    have h2 : j ≤ p / 2 := by omega
    exact hdes.2.2 j h1 h2 u hu

open Finset in
/-- Converse direction: a complex projective (p / 2)-design yields a constant phase-averaged power sum. -/
theorem complex_projective_design_phase_average_constant
    (d p N : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hN : 0 < N)
    (v : Fin N → EuclideanSpace ℂ (Fin d))
    (hdes : is_complex_projective_moment_design (p / 2) v)
    (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    ∃ C : ℝ, ∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 →
      (∑ i, phase_averaged_power_distance p R u (r • v i)) = C := by
  use complex_projective_design_phase_average_constant_c_val d p N r R
  intro u hu
  rw [complex_projective_design_phase_average_constant_sum_dist_eq p R r (le_of_lt hr) u v hdes.1]
  dsimp [complex_projective_design_phase_average_constant_c_val]
  apply sum_congr rfl
  intro j hj
  rw [complex_projective_design_phase_average_constant_sum_inner_pow_eq v hdes u hu j hj]
