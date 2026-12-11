import AFTD.Prelude

/-!
# gap_index_in_I

Topic: combinatorics   Node: 247f8112d038

Provenance: formalization of a published result. Source: arXiv:2612.14075, Section 3.3, equation (1)

The boolean decision function gap_index_in_I from ℕ to Bool evaluating to true if i ≤ 17, or 19 ≤ i && i ≤ 24, or 34 ≤ i && i ≤ 37, or 39 ≤ i && i ≤ 54, and false otherwise.
-/

/-- The boolean decision function for gap index set I = [0, 17] ∪ [19, 24] ∪ [34, 37] ∪ [39, 54]. -/
def gap_index_in_I (i : ℕ) : Bool := (i ≤ 17) || (19 ≤ i && i ≤ 24) || (34 ≤ i && i ≤ 37) || (39 ≤ i && i ≤ 54)
