import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanTwoExtremeDonorsSufficeForPermanentAscentBudget
import AFTD.Kb.Tcs.RecamanPermanentAscentFloorReadingSpacing
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore

/-!
# recaman_full_floor_import_receiver_budget

Topic: combinatorics   Node: d5a627777b7d

Provenance: helper lemma. OP-2872; arXiv:2612.03291v1 §§7, 9.2. AFTD extreme-floor reduction.

For an ascending bridge, count the internal witnesses including its terminal rise and add the number of floor demands. Multiplying two to this power by one plus the roof descent count must give at most two to the descent count times one plus the total price of the demands.
-/

namespace RecamanFullReceiver
open RecamanWordInterface RecamanFullImports RecamanSharp RecamanProgram

def full (w : List Bool) : Prop :=
  ∃ l : List Nat, (∀ v∈l, v=3 ∨ v=8 ∨ 13≤v) ∧
    sums (1::l)=insert 0 (demands (w++[true])) ∧
    ((roofDown w).card+1)*2^(score [] (w++[true])+(1::l).length) ≤
      (total (1::l)+1)*2^(w.count false)


end RecamanFullReceiver

def recaman_full_floor_import_receiver_budget (w : List Bool) : Prop := RecamanFullReceiver.full w
