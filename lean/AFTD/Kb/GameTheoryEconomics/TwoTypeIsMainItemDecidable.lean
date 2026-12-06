import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoTypeIsMainItem
import AFTD.Kb.GameTheoryEconomics.TwoTypeAsymmetryGood

/-!
# two_type_is_main_item_decidable

Topic: fair_division   Node: e2437f9ba525

Provenance: helper lemma. step towards two_type_mms_allocation_iff

The property of being a main item is decidable.
-/

/-- Decidability of the main-item predicate, needed for filtering bundles. -/
instance two_type_is_main_item_decidable (l : ℕ) : DecidablePred (two_type_is_main_item l) := fun g => by unfold two_type_is_main_item; infer_instance
