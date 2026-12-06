import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkCycleRootedSplicePositionFormula
import AFTD.Kb.Tcs.CycleTwoArmSpliceMarginCoversLargeParameters

/-!
# cycle_two_arm_splice_girth_seven_through_nine_small_box

Topic: graphs   Node: be6d33d7689c

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

For girths 7 through 9 and positive ordered arm lengths through nine, the exact common-root gain exceeds the two-arm radius charge.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
open CycleGain CycleMargin
namespace CycleSmall
theorem g7 : ∀ a b : Fin 10, 1≤a.val → a.val≤b.val → penalty 7 a b < model 7 a b := by
  decide +kernel

theorem g8 : ∀ a b : Fin 10, 1≤a.val → a.val≤b.val → penalty 8 a b < model 8 a b := by
  decide +kernel

theorem g9 : ∀ a b : Fin 10, 1≤a.val → a.val≤b.val → penalty 9 a b < model 9 a b := by
  decide +kernel

end CycleSmall

theorem cycle_two_arm_splice_girth_seven_through_nine_small_box (g a b : ℕ) (hg : 7≤g) (hg' : g≤9) (ha : 1≤a) (hab : a≤b) (hb : b≤9) : CycleMargin.penalty g a b < CycleGain.model g a b := by
  let i : Fin 10 := ⟨a,by omega⟩
  let j : Fin 10 := ⟨b,by omega⟩
  interval_cases g
  · exact CycleSmall.g7 i j ha hab
  · exact CycleSmall.g8 i j ha hab
  · exact CycleSmall.g9 i j ha hab
