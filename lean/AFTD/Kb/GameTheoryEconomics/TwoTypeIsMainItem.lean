import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoTypeAsymmetryGood

/-!
# two_type_is_main_item

Topic: fair_division   Node: c3f852015207

Provenance: helper lemma. step towards two_type_mms_allocation_iff

A good is a main item if it is one of the average, small or large items; the fillers (top, intermediate, bottom) are the goods that are not main items.
-/

/-- A good is a main item if it is average, small or large; the remaining goods are the fillers. -/
def two_type_is_main_item (l : ℕ) (g : TwoTypeAsymmetryGood l) : Prop := (∃ (k : Fin (l + 1)) (i : Fin (3 * 2 ^ (k : ℕ))), g = TwoTypeAsymmetryGood.average_item k i) ∨
    (∃ (k : Fin (l + 1)) (i : Fin (2 * 2 ^ (k : ℕ))), g = TwoTypeAsymmetryGood.small_item k i) ∨
    (∃ (k : Fin (l + 1)) (i : Fin (2 ^ (k : ℕ))), g = TwoTypeAsymmetryGood.large_item k i)
