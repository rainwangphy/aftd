import AFTD.Prelude
import AFTD.Kb.Physics.ThreeMassOddGapChainContrastLowerBound
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast

/-!
# three_mass_odd_gap_chain_contrast_exponent_above_two

Topic: classical_mechanics   Node: bfb34f9440f3

Provenance: original. Related work: Partial result on open problem OP-3551 (posed here on arXiv:2008.01685 (Phys. Rev. E 102, 023005 (2020), on mass-spring chains acting as a perfect Newton's cradle)): the second half of the conjecture, restricted to exponents α > 2, where chains of three masses already suffice.

For every real α > 2 and every real C' > 0 there is an odd natural number D ≥ 3 such that every m : Fin 3 → ℝ and k : Fin 2 → ℝ with is_odd_gap_symmetric_spring_chain 2 D m k satisfy 1 + C' / D^α < spring_chain_contrast m k (D^α a real power).
-/

theorem three_mass_odd_gap_chain_contrast_exponent_above_two (α : ℝ) (hα : 2 < α) (C' : ℝ) (hC : 0 < C') :
    ∃ D : ℕ, Odd D ∧ 3 ≤ D ∧ ∀ (m : Fin 3 → ℝ) (k : Fin 2 → ℝ), is_odd_gap_symmetric_spring_chain 2 D m k →
      1 + C' / (D : ℝ) ^ α < spring_chain_contrast m k := by
  have ht := (tendsto_rpow_atTop (sub_pos.2 hα)).eventually_gt_atTop (2 * C')
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 ht
  refine ⟨2 * ⌈|x0|⌉₊ + 3, ⟨⌈|x0|⌉₊ + 1, by ring⟩, by omega, fun m k h => ?_⟩
  have hlb := three_mass_odd_gap_chain_contrast_lower_bound _ m k h
  refine lt_of_lt_of_le ?_ hlb
  generalize hD : ((2 * ⌈|x0|⌉₊ + 3 : ℕ) : ℝ) = d
  have hd0 : x0 ≤ d := by
    rw [← hD]; push_cast
    have := Nat.le_ceil |x0|
    have := le_abs_self x0
    linarith [Nat.cast_nonneg (α := ℝ) ⌈|x0|⌉₊]
  have hdpos : (0 : ℝ) < d := by
    rw [← hD]; positivity
  have hgt := hx0 d hd0
  have e : d ^ α = d ^ (α - 2) * d ^ 2 := by
    rw [← Real.rpow_natCast d 2, ← Real.rpow_add hdpos]
    congr 1; push_cast; ring
  have hpow : 0 < d ^ (α - 2) := Real.rpow_pos_of_pos hdpos _
  have hd2 : 0 < d ^ 2 := by positivity
  rw [e]
  have : C' / (d ^ (α - 2) * d ^ 2) < 1 / (2 * d ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith
