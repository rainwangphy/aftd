import AFTD.Prelude
import AFTD.Kb.Tcs.IsPathRainbowCommon
import AFTD.Kb.Tcs.PathRainbowDensity
import AFTD.Kb.Tcs.RainbowPathDegreeVariance
import AFTD.Kb.Tcs.RainbowPathLargePaletteStability
import AFTD.Kb.Tcs.RainbowPathRecurrenceStability
import AFTD.Kb.Tcs.IsColorProbabilityGraphon

/-!
# op_4899_rainbow_commonness_threshold_paths

Topic: combinatorics   Node: 314c83634595

Provenance: formalization of a published result. Source: arXiv:2612.51107 lines 190-193

For every integer ℓ ≥ 6, there exists a finite threshold q*(ℓ) ≥ ℓ such that the path P_ℓ on ℓ vertices (with ℓ - 1 edges) is q-rainbow common for every integer q ≥ q*(ℓ).
-/

/-- Open problem OP-4899: existence of a finite rainbow commonness threshold for paths on at least six vertices. -/
theorem op_4899_rainbow_commonness_threshold_paths :
  ∀ ℓ : ℕ, 6 ≤ ℓ → ∃ q_star : ℕ, ℓ ≤ q_star ∧ ∀ q : ℕ, q_star ≤ q → is_path_rainbow_common (ℓ - 1) q := by
  intro ℓ hℓ
  have hm : 2 ≤ ℓ - 1 := by omega
  have large := (RP.cutoff_large hm).1
  refine ⟨RP.cutoff (ℓ-1),by omega,?_⟩
  intro q hq W hW
  have bound := (rainbow_path_large_palette_stability hm hq W hW).1
  exact (le_add_of_nonneg_right (div_nonneg (RP.variance_nn W) (by norm_num : (0:ℝ) ≤ 2))).trans bound
