import AFTD.Prelude
import AFTD.Kb.Tcs.GapIndexInI

/-!
# gap_index_in_J

Topic: combinatorics   Node: 13e73ec65e0c

Provenance: formalization of a published result. Source: arXiv:2612.14075, Section 3.3, equation (1)

The boolean decision function gap_index_in_J from ℕ to Bool defined by evaluating gap_index_in_I at 72 - i.
-/

/-- The boolean decision function for reflected gap index set J = {72 - i : i ∈ I}. -/
def gap_index_in_J (i : ℕ) : Bool := gap_index_in_I (72 - i)
