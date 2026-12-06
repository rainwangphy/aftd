import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoTypeAsymmetryGood

/-!
# two_type_deficit

Topic: fair_division   Node: 6967a6bc1845

Provenance: formalization of a published result. Source: arXiv:2612.06238, Definition 2.3

The deficit function assigning a real number to each good in TwoTypeAsymmetryGood l for agent type τ : Fin 2: 3 for top_filler, 2 for intermediate_filler _ _, 0 for bottom_filler _, and for main items at level k : Fin (l + 1): if k.val % 2 = 0 then (τ.val : ℝ) else 1 - (τ.val : ℝ) for average_item k _, and if k.val % 2 = 0 then 1 - (τ.val : ℝ) else (τ.val : ℝ) for small_item k _ and large_item k _.
-/

/-- Deficit function d_tau for agent type tau in {0, 1}. -/
def two_type_deficit (l : ℕ) (τ : Fin 2) : TwoTypeAsymmetryGood l → ℝ
| .top_filler => 3
| .intermediate_filler _ _ => 2
| .bottom_filler _ => 0
| .average_item k _ => if k.val % 2 = 0 then (τ.val : ℝ) else 1 - (τ.val : ℝ)
| .small_item k _ => if k.val % 2 = 0 then 1 - (τ.val : ℝ) else (τ.val : ℝ)
| .large_item k _ => if k.val % 2 = 0 then 1 - (τ.val : ℝ) else (τ.val : ℝ)
