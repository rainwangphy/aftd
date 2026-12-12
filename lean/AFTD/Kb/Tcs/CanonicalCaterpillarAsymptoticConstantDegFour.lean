import AFTD.Prelude
import AFTD.Kb.Tcs.CanonicalCaterpillarAsymptoticConstant

/-!
# canonical_caterpillar_asymptotic_constant_deg_four

Topic: graphs   Node: ef67848b1204

Provenance: original. Related work: arXiv:2612.16448 Sec. 7, para. 2

The asymptotic constant `canonical_caterpillar_asymptotic_constant 4` for maximum degree 4 is equal to 35 / 39.
-/

/-- The asymptotic constant c_4 for maximum degree 4 equals 35/39. -/
theorem canonical_caterpillar_asymptotic_constant_deg_four :
    canonical_caterpillar_asymptotic_constant 4 = 35 / 39 := by
  norm_num [canonical_caterpillar_asymptotic_constant]
