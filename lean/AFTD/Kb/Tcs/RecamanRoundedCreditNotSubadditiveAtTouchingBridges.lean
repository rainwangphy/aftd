import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanTwoExtremeDonorsSufficeForPermanentAscentBudget
import AFTD.Kb.Tcs.RecamanPermanentAscentFloorReadingSpacing
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation

/-!
# recaman_rounded_credit_not_subadditive_at_touching_bridges

Topic: combinatorics   Node: 64e1487f495f

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. Touching-bridge tests 60100 and 60104.

Two ascending bridges, each with a descent from every positive level, have integer import deficits minus two and zero. When joined at their common boundary vertex, their deficit is minus one. Thus the rounded test need not be subadditive at a shared vertex, even with a single descent at the adjoining levels.
-/

namespace RecamanContact
open RecamanWordInterface RecamanFullImports RecamanSharp

def bridge (w : List Bool) (H : Nat) : Prop :=
  atHeight w w.length = H ∧
    (∀ i : Fin (w.length+1), 0≤path w i ∧ path w i≤H) ∧
    (∀ h : Fin H, 0<(departures w false ((h.val:Int)+1)).card)

def value (w : List Bool) (H : Nat) (g : List Nat) : Int :=
  (Nat.log 2 ((departures w false H).card+1):Int)+score [] (w++[true])+g.length-
    Nat.log 2 (total g+1)-w.count false

def a : List Bool := [true,true,false,false,true,false,true,false,true,true,true,false,true]
def b : List Bool := [true,true,false,false,true,true]
end RecamanContact

theorem recaman_rounded_credit_not_subadditive_at_touching_bridges :
    ∃ a b : List Bool, RecamanContact.bridge a 3 ∧ RecamanContact.bridge b 2 ∧
      (RecamanWordInterface.departures a false 3).card=1 ∧
      (RecamanWordInterface.departures b false 1).card=1 ∧
      RecamanFullImports.sums [1,8,3,3]=insert 0 (RecamanWordInterface.demands (a++[true])) ∧
      RecamanFullImports.sums [1,8]=insert 0 (RecamanWordInterface.demands (b++[true])) ∧
      RecamanFullImports.sums [1,8,3,3]=insert 0 (RecamanWordInterface.demands ((a++b)++[true])) ∧
      RecamanContact.value a 3 [1,8,3,3] = -2 ∧ RecamanContact.value b 2 [1,8] = 0 ∧
      RecamanContact.value (a++b) 5 [1,8,3,3] = -1 := by
  refine ⟨RecamanContact.a,RecamanContact.b,?_⟩
  unfold RecamanContact.bridge
  set_option maxRecDepth 16384 in
    decide +kernel
