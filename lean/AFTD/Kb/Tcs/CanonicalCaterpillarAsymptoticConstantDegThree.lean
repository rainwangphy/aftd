import AFTD.Prelude
import AFTD.Kb.Tcs.CanonicalCaterpillarAsymptoticConstant

/-!
# canonical_caterpillar_asymptotic_constant_deg_three

Topic: graphs   Node: e2c7a17a1e2e

Provenance: formalization of a published result. Source: arXiv:2612.16448 Sec. 6, Cor. 6.3

The asymptotic constant `canonical_caterpillar_asymptotic_constant 3` for maximum degree 3 is equal to 15 / 16.
-/

/-- The asymptotic constant c_3 for maximum degree 3 equals 15/16. -/
theorem canonical_caterpillar_asymptotic_constant_deg_three :
    canonical_caterpillar_asymptotic_constant 3 = 15 / 16 := by
  simp [canonical_caterpillar_asymptotic_constant]
  norm_num
