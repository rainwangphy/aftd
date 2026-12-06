import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoTypeBaseWeight

/-!
# two_type_mms_value

Topic: fair_division   Node: 6a3e508855e3

Provenance: formalization of a published result. Source: arXiv:2612.06238, Lemma 2.2

The maximin share value as a real number for both agent types in the two-type fair division instance of parameter l : ℕ, defined by two_type_mms_value l = 4 * two_type_base_weight l - 3.
-/

/-- Maximin share value mu = 4W - 3 = 96l + 65 for both agent types. -/
def two_type_mms_value (l : ℕ) : ℝ := 4 * two_type_base_weight l - 3
