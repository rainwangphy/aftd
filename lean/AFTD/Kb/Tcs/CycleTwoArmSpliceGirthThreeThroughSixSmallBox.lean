import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkCycleRootedSplicePositionFormula
import AFTD.Kb.Tcs.CycleTwoArmSpliceMarginCoversLargeParameters

/-!
# cycle_two_arm_splice_girth_three_through_six_small_box

Topic: graphs   Node: 7171ab2761b7

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

For girths 3 through 6 and positive ordered arm lengths through nine, the exact common-root gain exceeds the two-arm radius charge.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
open CycleGain CycleMargin
namespace CycleSmall
theorem g3 : ∀ a b : Fin 10, 1≤a.val → a.val≤b.val → penalty 3 a b < model 3 a b := by
  decide +kernel

theorem g4 : ∀ a b : Fin 10, 1≤a.val → a.val≤b.val → penalty 4 a b < model 4 a b := by
  decide +kernel

theorem g5 : ∀ a b : Fin 10, 1≤a.val → a.val≤b.val → penalty 5 a b < model 5 a b := by
  decide +kernel

theorem g6 : ∀ a b : Fin 10, 1≤a.val → a.val≤b.val → penalty 6 a b < model 6 a b := by
  decide +kernel

end CycleSmall

theorem cycle_two_arm_splice_girth_three_through_six_small_box (g a b : ℕ) (hg : 3≤g) (hg' : g≤6) (ha : 1≤a) (hab : a≤b) (hb : b≤9) : CycleMargin.penalty g a b < CycleGain.model g a b := by
  let i : Fin 10 := ⟨a,by omega⟩
  let j : Fin 10 := ⟨b,by omega⟩
  interval_cases g
  · exact CycleSmall.g3 i j ha hab
  · exact CycleSmall.g4 i j ha hab
  · exact CycleSmall.g5 i j ha hab
  · exact CycleSmall.g6 i j ha hab
