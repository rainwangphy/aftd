import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanTwoExtremeDonorsSufficeForPermanentAscentBudget
import AFTD.Kb.Tcs.RecamanProgramAllSuffixWitnesses
import AFTD.Kb.Tcs.RecamanPermanentAscentFloorReadingSpacing
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore

/-!
# recaman_rounded_import_condition

Topic: combinatorics   Node: 76135a1b47ce

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. Integer rounding of the full import price at a permanent ascent.

On every ascending bridge w that does not split at a single permanent rise into two ascending bridges, require the internal score of w followed by one rise, plus the number of floor demands and the integer output credit, to be at most the descents of w plus the integer credit of the full import price. Integer credit at count n means the floor of log base two of n plus one.
-/

namespace RecamanBridgeComposition
open RecamanProgram RecamanSharp RecamanWordInterface RecamanFullImports

def finish (w : List Bool) := (sig w).1
def bounded (w : List Bool) : Prop := ∀ i≤w.length, 0≤atHeight w i ∧ atHeight w i≤finish w
def ceiling (w : List Bool) : Prop := ∀ i≤w.length, atHeight w i≤finish w
def topDown (w : List Bool) := (departures w false (finish w)).card
def irreducible (w : List Bool) : Prop := ¬∃ a b : List Bool, w=(a++[true])++b ∧ bounded a ∧ bounded b
def fullLog (w : List Bool) : Prop :=
  ∀ l : List Nat, (∀ v∈l, v=3 ∨ v=8 ∨ 13≤v) →
    sums (1::l)=insert 0 (demands (w++[true])) →
    Nat.log 2 (topDown w+1)+(score [] (w++[true])+(1::l).length)≤
      Nat.log 2 (total (1::l)+1)+w.count false

end RecamanBridgeComposition

def recaman_rounded_import_condition : Prop := ∀ w : List Bool, RecamanBridgeComposition.bounded w → RecamanBridgeComposition.irreducible w →
    RecamanBridgeComposition.fullLog w
