import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanPermanentAscentFloorReadingSpacing
import AFTD.Kb.Tcs.RecamanTwoExtremeDonorsSufficeForPermanentAscentBudget
import AFTD.Kb.Tcs.RecamanRoundedCreditNotSubadditiveAtTouchingBridges
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation

/-!
# recaman_largest_ceiling_deficit_potential_fails

Topic: combinatorics   Node: 43e1146d5e9d

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. Join the height-one oscillating donor to the receiver +-+++--++ by one rise and verify both stocks and the gain.

A donor with ceiling deficits one through four and a receiver with only deficit four give one more witnessed rise than receiver descents, including the outgoing rise. Every integer potential of the largest deficit gives the same credit on both sides and fails to cover that gain.
-/

theorem recaman_largest_ceiling_deficit_potential_fails :
    ∃ x y : List Bool, RecamanContact.bridge x 1 ∧ RecamanContact.bridge y 3 ∧
      RecamanWordInterface.positiveStock x = {1,2,3,4} ∧
      RecamanWordInterface.positiveStock y = {4} ∧
      RecamanSharp.score (x++[true]) (y++[true]) = y.count false + 1 ∧
      ∀ P : Nat → Int,
        P 4 + (y.count false:Int) < P 4 + (RecamanSharp.score (x++[true]) (y++[true]):Int) := by
  refine ⟨[true,false,true,false,true,false,true,false,true],[true,false,true,true,true,false,false,true,true],?_⟩
  suffices h : ∀ x y : List Bool, RecamanContact.bridge x 1 ∧ RecamanContact.bridge y 3 ∧
      RecamanWordInterface.positiveStock x = {1,2,3,4} ∧
      RecamanWordInterface.positiveStock y = {4} ∧
      RecamanSharp.score (x++[true]) (y++[true]) = y.count false + 1 →
      RecamanContact.bridge x 1 ∧ RecamanContact.bridge y 3 ∧
      RecamanWordInterface.positiveStock x = {1,2,3,4} ∧
      RecamanWordInterface.positiveStock y = {4} ∧
      RecamanSharp.score (x++[true]) (y++[true]) = y.count false + 1 ∧
      ∀ P : Nat → Int, P 4 + (y.count false:Int) <
        P 4 + (RecamanSharp.score (x++[true]) (y++[true]):Int) by
    apply h
    unfold RecamanContact.bridge
    decide +kernel
  rintro x y ⟨a,b,c,d,e⟩
  refine ⟨a,b,c,d,e,?_⟩
  intro P
  omega
