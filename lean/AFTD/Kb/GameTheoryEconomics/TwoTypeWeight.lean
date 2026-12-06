import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoTypeAsymmetryGood

/-!
# two_type_weight

Topic: fair_division   Node: dc76858d3ebd

Provenance: formalization of a published result. Source: arXiv:2612.06238, Section 2.1

The base weight function assigning to each good in TwoTypeAsymmetryGood l a real number: 24 * (l : ℝ) + 8 for top_filler, 24 * ((l : ℝ) - (k.val : ℝ)) - 8 for intermediate_filler k _, 8 for bottom_filler _, 8 * (k.val : ℝ) + 3 for average_item k _, 8 * (k.val : ℝ) + 2 for small_item k _, and 8 * (k.val : ℝ) + 5 for large_item k _.
-/

/-- Base weight w of each good in the two-type fair division instance. -/
def two_type_weight (l : ℕ) : TwoTypeAsymmetryGood l → ℝ
| .top_filler => 24 * (l : ℝ) + 8
| .intermediate_filler k _ => 24 * ((l : ℝ) - (k.val : ℝ)) - 8
| .bottom_filler _ => 8
| .average_item k _ => 8 * (k.val : ℝ) + 3
| .small_item k _ => 8 * (k.val : ℝ) + 2
| .large_item k _ => 8 * (k.val : ℝ) + 5
