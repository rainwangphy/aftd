import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LegalCopMove

/-!
# legal_cop_move_refl

Topic: combinatorial_games   Node: 48f22b5329a7

Provenance: helper lemma. arXiv:2612.35905, Section 1

For any graph G and any list of cop positions C, the cops can legally remain at their current positions.
-/

/-- Every cop position list can legally stay in place. -/
theorem legal_cop_move_refl {V : Type*} (G : SimpleGraph V) (C : List V) : LegalCopMove G C C := by
  induction C with
  | nil => exact LegalCopMove.nil
  | cons c cs ih => exact LegalCopMove.cons (Or.inl rfl) ih
