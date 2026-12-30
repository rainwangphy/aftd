import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteMarkedTriangleReduction
import AFTD.Kb.Tcs.BipartiteTwoContactReduction
import AFTD.Kb.Tcs.BipartiteTilingOfOverlappingExtensions
import AFTD.Kb.Tcs.BipartiteTilingOfFourLinkRepair

/-!
# bipartite_blocked_mobile_triangle

Topic: graphs   Node: a692b0ec5c47

Provenance: helper lemma. OP-3897, arXiv:2612.27174 section 6. IN-3425, transport of one marked triangle on the six-link route. See the session 5 triangle note.

On a Boolean matrix with half-true rows and columns match rows vertically at each column by an involution exchanging opposite entries, directing each match from true to false. Pin both vertical matches of an alternating rectangle. The discrepancy on an ordered row pair counts directed matches minus the reverse count. Suppose it equals the signed edge sum of a→b→c→d→a for some rows, repetitions allowed. Mark one of the ordered triples abc, bcd, cda, dab. With any rotation xyz of the current triple, use a column containing the unpinned match x→y where z is present, unpinned and distinct from x and y. Exchange the two partners. If the match at z was z→w, update the triple to xwz. If it was w→z, update to wyz. Transport means every such input has some choice of the initial marking and a finite sequence of these moves reaching zero discrepancy, possibly immediately. For the explicit eight by six board and vertical matching in LinkSquare.Mobile.Example the margins and vertical matches satisfy these conditions with pinned rows 0,3 and columns 1,5, and square 0123. With the prescribed initial marking 012 no such sequence reaches zero.
-/

namespace LinkSquare.Mobile.Example
open DistantSwitch LinkSquare.Flow

def smallBoard : Fin 8 → Fin 6 → Bool :=
  ![![true,true,false,false,true,false],![false,true,false,true,true,false],
    ![true,false,true,true,false,false],![true,false,false,true,false,true],
    ![false,false,true,false,true,true],![true,false,true,true,false,false],
    ![false,true,true,false,false,true],![false,true,false,false,true,true]]

def smallPairs : Fin 8 → Fin 6 → Fin 8 :=
  ![![1,3,5,3,5,3],![0,2,6,4,6,4],![6,1,3,7,7,6],![4,0,2,0,4,0],
    ![3,7,7,1,3,1],![7,6,0,6,0,7],![2,5,1,5,1,2],![5,4,4,2,2,5]]

def afterPivot := patchColumn smallPairs 0 6 0

lemma orbitClosed (y : Mark 8 6) (x : Mark 8 6)
    (init : x = (smallPairs,0,1,2) ∨ x = (afterPivot,0,6,2))
    (move : Pivot smallBoard 0 3 1 5 x y) :
    y = (smallPairs,0,1,2) ∨ y = (afterPivot,0,6,2) := by
  rcases init with rfl|rfl
  · have yes : ∀ t, Live smallBoard 0 3 1 5 smallPairs 0 1 2 t → t = 0 := by unfold Live; decide
    have n1 : ∀ t, ¬ Live smallBoard 0 3 1 5 smallPairs 1 2 0 t := by unfold Live; decide
    have n2 : ∀ t, ¬ Live smallBoard 0 3 1 5 smallPairs 2 0 1 t := by unfold Live; decide
    obtain ⟨t,⟨ok,rfl⟩|⟨ok,_⟩|⟨ok,_⟩⟩ := move
    · rw [yes t ok]
      exact Or.inr rfl
    · exact (n1 t ok).elim
    · exact (n2 t ok).elim
  · have yes : ∀ t, Live smallBoard 0 3 1 5 afterPivot 0 6 2 t → t = 0 := by unfold Live; decide
    have n1 : ∀ t, ¬ Live smallBoard 0 3 1 5 afterPivot 6 2 0 t := by unfold Live; decide
    have n2 : ∀ t, ¬ Live smallBoard 0 3 1 5 afterPivot 2 0 6 t := by unfold Live; decide
    obtain ⟨t,⟨ok,rfl⟩|⟨ok,_⟩|⟨ok,_⟩⟩ := move
    · rw [yes t ok]
      have back : patchColumn afterPivot 0 1 0 = smallPairs := by
        have eq : ∀ a b, patchColumn afterPivot 0 1 0 a b = smallPairs a b := by decide
        exact funext (fun a => funext (eq a))
      left
      change (patchColumn afterPivot 0 1 0,0,1,2) = (smallPairs,0,1,2)
      rw [back]
    · exact (n1 t ok).elim
    · exact (n2 t ok).elim

end LinkSquare.Mobile.Example

open DistantSwitch LinkSquare LinkSquare.Flow LinkSquare.Mobile LinkSquare.Mobile.Example in
theorem bipartite_blocked_mobile_triangle :
    Regular smallBoard ∧ Alt smallBoard 0 3 1 5 ∧ State smallBoard 0 3 1 5 smallPairs ∧
    Form smallBoard smallPairs 0 1 2 3 ∧ ¬ Wins smallBoard 0 3 1 5 smallPairs 0 1 2 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold DistantSwitch.Regular DistantSwitch.half
    decide +kernel
  · unfold DistantSwitch.Alt
    decide
  · unfold LinkSquare.Flow.State LinkSquare.Vertical
    decide
  · unfold LinkSquare.Flow.Form
    decide +kernel
  · rintro ⟨x,reach,zero⟩
    have nz : x = (smallPairs,0,1,2) ∨ x = (afterPivot,0,6,2) := by
      clear zero
      induction reach with
      | refl => exact Or.inl rfl
      | tail _ mv ih => exact orbitClosed _ _ ih mv
    rcases nz with rfl|rfl
    · exact (show gap smallBoard smallPairs 2 3 ≠ 0 by decide +kernel) (zero 2 3)
    · exact (show gap smallBoard afterPivot 2 3 ≠ 0 by decide +kernel) (zero 2 3)
