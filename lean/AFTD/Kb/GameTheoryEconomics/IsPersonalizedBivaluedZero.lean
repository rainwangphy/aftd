import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPersonalizedBivalued

/-!
# is_personalized_bivalued_zero

Topic: fair_division   Node: 7a319873d1f1

Provenance: helper lemma. folklore

The zero item value profile on n agents and m items is personalized bivalued.
-/

/-- Sanity lemma: the zero valuation profile is personalized bivalued. -/
theorem is_personalized_bivalued_zero (m n : ℕ) :
    is_personalized_bivalued (fun (_ : Fin n) (_ : Fin m) => (0 : ℝ)) := by
  intro i
  refine ⟨0, 0, le_refl 0, le_refl 0, ?_⟩
  intro g
  left
  rfl
