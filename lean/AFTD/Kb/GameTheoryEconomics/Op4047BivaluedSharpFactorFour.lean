import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BivaluedSharpFactor

/-!
# op_4047_bivalued_sharp_factor_four

Topic: fair_division   Node: efa7f3d1a14d

Provenance: helper lemma. arXiv:2612.28336

The bivalued sharp groupwise factor for four agents equals the real number 12/13.
-/

/-- The bivalued sharp groupwise factor for four agents is 12/13. -/
theorem op_4047_bivalued_sharp_factor_four :
    bivalued_sharp_factor 4 = 12 / 13 := by
  simp [bivalued_sharp_factor]
