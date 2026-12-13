import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanPermanentAscentFloorReadingSpacing
import AFTD.Kb.Tcs.RecamanTwoExtremeDonorsSufficeForPermanentAscentBudget
import AFTD.Kb.Tcs.RecamanRoundedCreditNotSubadditiveAtTouchingBridges
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation

/-!
# recaman_two_touching_cuts_both_lose_credit

Topic: combinatorics   Node: 650fda522189

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. Evaluate all five demand sets and scores in the decomposition with lengths eleven, three and six.

A 20-step ascending bridge has zero rounded deficit and two distinct touching cuts, each splitting it into factors with deficits minus one and zero.
-/

namespace RecamanTwoCuts
def atValue (w : List Bool) (H : Nat) (g : List Nat) (v : Int) : Prop :=
  RecamanFullImports.sums g = insert 0 (RecamanWordInterface.demands (w++[true])) ∧
  RecamanContact.value w H g=v
end RecamanTwoCuts
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem recaman_two_touching_cuts_both_lose_credit :
    ∃ a b c : List Bool, RecamanContact.bridge a 3 ∧ RecamanContact.bridge b 1 ∧
      RecamanContact.bridge c 2 ∧
      RecamanTwoCuts.atValue (a++b++c) 6 [1,22] 0 ∧
      RecamanTwoCuts.atValue a 3 [1,22] (-1) ∧
      RecamanTwoCuts.atValue (b++c) 3 [1,3] 0 ∧
      RecamanTwoCuts.atValue (a++b) 4 [1,22] (-1) ∧
      RecamanTwoCuts.atValue c 2 [1,8] 0 := by
  refine ⟨[true,true,true,false,true,false,false,false,true,true,true],[true,false,true],[true,true,false,false,true,true],?_⟩
  unfold RecamanContact.bridge RecamanTwoCuts.atValue
  decide +kernel
