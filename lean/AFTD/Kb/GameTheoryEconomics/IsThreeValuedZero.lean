import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsThreeValued

/-!
# is_three_valued_zero

Topic: fair_division   Node: 53712753e439

Provenance: helper lemma. arXiv:2612.47109 Sec. 8

The constant zero valuation profile from any agent type to item type is three-valued.
-/

/-- The all-zero valuation profile is three-valued. -/
theorem is_three_valued_zero (Agent Item : Type*) :
    is_three_valued (fun (_ : Agent) (_ : Item) => (0 : ℝ)) := by
  refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun _ _ => Or.inl rfl⟩
