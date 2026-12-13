import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanPermanentAscentFloorReadingSpacing
import AFTD.Kb.Tcs.RecamanTwoExtremeDonorsSufficeForPermanentAscentBudget
import AFTD.Kb.Tcs.RecamanRoundedCreditNotSubadditiveAtTouchingBridges
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation

/-!
# recaman_localized_unit_coefficient_fails

Topic: combinatorics   Node: 5e9807d01ab0

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. Check the descent layers and every signed suffix at the two top heights of the 32-step bridge followed by its outgoing rise.

The top-two logarithmic inequality can fail if three times the lower descent count plus two is replaced by the count plus two, even for an irreducible bridge of height four.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem recaman_localized_unit_coefficient_fails :
    ∃ w : List Bool, RecamanContact.bridge w 4 ∧
      let y := w++[true]
      let n := (RecamanWordInterface.departures w false 2).card
      let d := (RecamanWordInterface.departures w false 3).card
      let m := (RecamanWordInterface.departures w false 4).card
      let e := ((Finset.range y.length).filter (fun i =>
        y[i]?.getD false = true ∧ 3 ≤ RecamanWordInterface.atHeight y i ∧
        RecamanSharp.query (y.take i) = false)).card
      Nat.log 2 (n+2)+d+e < 3 + Nat.log 2 (m+1) := by
  refine ⟨[true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true,false,false,true,true,false,true,true,true,false,false,true,true],?_⟩
  unfold RecamanContact.bridge
  decide +kernel
