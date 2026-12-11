import AFTD.Prelude
import AFTD.Kb.Tcs.OptimalBiasedCompetitiveRatio

/-!
# op_3492_optimal_ratio_symmetry

Topic: online_algorithms   Node: e32b9b55e03d

Provenance: formalization of a published result. Source: arXiv:2612.17040 Sec. 5

For every real p with 0 < p and p < 1, optimalBiasedCompetitiveRatio p = optimalBiasedCompetitiveRatio (1 - p).
-/

/-- Symmetry of the optimal competitive ratio with respect to p and 1-p. -/
theorem op_3492_optimal_ratio_symmetry (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    optimalBiasedCompetitiveRatio p = optimalBiasedCompetitiveRatio (1 - p) := by
  have _ := hp0
  have _ := hp1
  unfold optimalBiasedCompetitiveRatio
  apply congrArg sInf
  ext R
  constructor <;> {
    rintro ⟨S₁, S₂, h1, h2, c, hc⟩
    refine ⟨S₂, S₁, h2, h1, c, fun t ht => ?_⟩
    have hct := hc t ht
    have hp : 1 - (1 - p) = p := sub_sub_cancel 1 p
    linarith
  }
