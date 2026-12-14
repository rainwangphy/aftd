import AFTD.Prelude
import AFTD.Kb.Physics.ThreeMassOddGapChainOfOddGaps
import AFTD.Kb.Physics.ThreeMassOddGapChainContrastLowerBound
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast

/-!
# three_mass_odd_gap_chain_contrast_inverse_square_attained

Topic: classical_mechanics   Node: 4f61275ed431

Provenance: original. Related work: Partial result on open problem OP-3551 (posed here on arXiv:2008.01685 (Phys. Rev. E 102, 023005 (2020), on mass-spring chains acting as a perfect Newton's cradle)): the three-mass lower bound 1 + 1/(2D²) is attained at D = 15 (gaps 15 and 11).

There are m : Fin 3 → ℝ and k : Fin 2 → ℝ with is_odd_gap_symmetric_spring_chain 2 15 m k and spring_chain_contrast m k = 1 + 1 / (2 * 15^2).
-/

theorem three_mass_odd_gap_chain_contrast_inverse_square_attained :
    ∃ (m : Fin 3 → ℝ) (k : Fin 2 → ℝ), is_odd_gap_symmetric_spring_chain 2 15 m k ∧
      spring_chain_contrast m k = 1 + 1 / (2 * (15 : ℝ) ^ 2) := by
  obtain ⟨m, k, h, hc⟩ := three_mass_odd_gap_chain_of_odd_gaps 15 11 15 (by decide) (by decide) (by norm_num) (by norm_num)
    (1 + 1 / (2 * (15 : ℝ) ^ 2)) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨m, k, h, le_antisymm hc (by simpa using three_mass_odd_gap_chain_contrast_lower_bound 15 m k h)⟩
