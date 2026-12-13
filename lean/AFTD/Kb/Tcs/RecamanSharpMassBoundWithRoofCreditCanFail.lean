import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanTwoExtremeDonorsSufficeForPermanentAscentBudget
import AFTD.Kb.Tcs.RecamanPermanentAscentFloorReadingSpacing
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation
import AFTD.Kb.Tcs.Weight

/-!
# recaman_sharp_mass_bound_with_roof_credit_can_fail

Topic: combinatorics   Node: 04355bdaca20

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. Failure of the local mass transfer in 60061.

For a bridge of height H with m roof descents, include the next rise and let M be the sum of two to the departure height over the rises. Writing e for the unwitnessed rise count, the local inequality 60 times (M plus m times two to the H plus one) at most 71 times (two to the e minus one) fails at H equal to two, even with no incoming donor.
-/

namespace RecamanMassObstruction
open RecamanWordInterface
def weight (w : List Bool) : Nat :=
  ∑ t ∈ Finset.range w.length,
    if w[t]?.getD false then (2:Nat)^(atHeight w t).toNat else 0
end RecamanMassObstruction

theorem recaman_sharp_mass_bound_with_roof_credit_can_fail :
    ∃ w : List Bool, RecamanWordInterface.atHeight w w.length=2 ∧
      (∀ i, 0 ≤ RecamanSharp.path w i ∧ RecamanSharp.path w i ≤ 2) ∧
      let u := w++[true]
      let e := u.count true-RecamanSharp.score [] u
      let m := (RecamanWordInterface.departures w false 2).card
      71*(2^e-1) < 60*(RecamanMassObstruction.weight u+m*2^(2+1)) := by
  refine ⟨[true,true,false,false,true,true],?_⟩
  decide +kernel
