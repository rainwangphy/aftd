import AFTD.Prelude

/-!
# two_type_base_weight

Topic: fair_division   Node: 179cac1cfac3

Provenance: formalization of a published result. Source: arXiv:2612.06238, Section 2.1

The target base weight W as a real number, equal to 24 * (l : ℝ) + 17 for a given parameter l : ℕ.
-/

/-- Target base bundle weight W = 24l + 17 as a real number for parameter l. -/
def two_type_base_weight (l : ℕ) : ℝ := 24 * (l : ℝ) + 17
