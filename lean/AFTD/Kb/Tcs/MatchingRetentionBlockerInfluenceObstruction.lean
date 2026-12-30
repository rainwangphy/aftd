import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOmissionObstruction
import AFTD.Kb.Tcs.MatchingRetentionTransferObstruction
import AFTD.Kb.Tcs.MatchingRetentionSeparateGaps

/-!
# matching_retention_blocker_influence_obstruction

Topic: combinatorics   Node: be70534eabb5

Provenance: helper lemma. IN-3515, OP-4566, arXiv:1801.05471 Conjecture 3. Tests of the two-family blocker estimates in blocker-gap.md. Experiments 91078, 91080, 91087, 91088, 91095, 91098, 93623.

For nested increasing families A and B write C for their disjoint occurrence and D for its dual. Subtract the size of C intersected with the disjoint occurrence of A and D from the reflected cut gap of B and D. On the displayed five-site pair without a singleton, deletion at the unique minimum of the B influences increases this expression from 2 to 4. Another five-site pair gives an increase from 0 to 2, and using B intersect D in place of A in the subtracted occurrence gives cost 5 against gap 3. On six sites deletion raises 1 to 2 and charging the whole occurrence costs 16 against 7. An arbitrary substitute D with no disjoint A,B,D can give gap zero and cost one on three sites.
-/

set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

namespace Retain.Loss
open Retain.Omissions Retain.Transfer

/-- Each bit of the output indexes a subset. Input generators are subset masks. -/
def generated (n : ℕ) (gs : List ℕ) : ℕ :=
  gs.foldl (fun t g => t ||| cone n g) 0

def lowWins := generated 5 [7,13,17,22]
def highWins := generated 5 [5,6,9,10,12,17,20,24]

/-- L for the two families a,b with the blocker of their disjoint occurrence. -/
def blockerLoss (n a b : ℕ) : ℤ :=
  let c := pair n a b
  let d := fill n a b
  Retain.Excess.gap n b d - pop n (c &&& pair n a d)

def influence (n b i : ℕ) : ℕ :=
  pop (n-1) (sectionAt n b i 1) - pop (n-1) (sectionAt n b i 0)

def deletedLoss (n a b i : ℕ) : ℤ :=
  blockerLoss (n-1) (sectionAt n a i 0) (sectionAt n b i 0)

end Retain.Loss

namespace Retain.Loss
open Retain.Omissions
def altA := generated 5 [7,13,17,22,28]
def altB := generated 5 [4,9,10,17,18]
def altD := fill 5 altA altB
def largeA := generated 6 [7,13,22,27,48]
def largeB := generated 6 [6,11,13,28,41,48]
def largeD := fill 6 largeA largeB
def threeA := generated 3 [3,5,6]
def threeB := generated 3 [2,5]
def threeD := generated 3 [1,4]
end Retain.Loss

open Retain.Omissions Retain.Loss in
/-- For nested increasing families A and B write C for their disjoint occurrence and D for its dual. Subtract the size of C intersected with the disjoint occurrence of A and D from the reflected cut gap of B and D. On the displayed five-site pair without a singleton, deletion at the unique minimum of the B influences increases this expression from 2 to 4. Another five-site pair gives an increase from 0 to 2, and using B intersect D in place of A in the subtracted occurrence gives cost 5 against gap 3. On six sites deletion raises 1 to 2 and charging the whole occurrence costs 16 against 7. An arbitrary substitute D with no disjoint A,B,D can give gap zero and cost one on three sites. -/
theorem matching_retention_blocker_influence_obstruction :
    (expand 5 lowWins = lowWins ∧ expand 5 highWins = highWins ∧
      lowWins &&& highWins = lowWins ∧
      (∀ i : Fin 5, ¬ highWins.testBit (1 <<< i.val)) ∧
      pair 5 lowWins (pair 5 lowWins highWins) = 0 ∧
      blockerLoss 5 lowWins highWins = 2 ∧
      (List.range 5).map (influence 5 highWins) = [4,2,6,6,4] ∧
      (List.range 5).map (deletedLoss 5 lowWins highWins) = [0,4,2,2,0]) ∧
    ((altA &&& altB = altA ∧ pair 5 altA (pair 5 altA altB) = 0 ∧
        blockerLoss 5 altA altB = 0 ∧ deletedLoss 5 altA altB 2 = 2 ∧
        Retain.Excess.gap 5 altB altD = 3 ∧
        pop 5 (pair 5 altA altB &&& pair 5 (altB &&& altD) altD) = 5) ∧
      (largeA &&& largeB = largeA ∧ pair 6 largeA (pair 6 largeA largeB) = 0 ∧
        (∀ i : Fin 6, ¬ largeB.testBit (1 <<< i.val)) ∧
        blockerLoss 6 largeA largeB = 1 ∧ deletedLoss 6 largeA largeB 1 = 2 ∧
        Retain.Excess.gap 6 largeB largeD = 7 ∧ pop 6 (pair 6 largeA largeD) = 16) ∧
      (threeA &&& (threeB &&& threeD) = threeA ∧
        pair 3 threeA (pair 3 threeB threeD) = 0 ∧ threeD ≠ fill 3 threeA threeB ∧
        Retain.Excess.gap 3 threeB threeD = 0 ∧
        pop 3 (pair 3 threeA threeB &&& pair 3 threeA threeD) = 1)) := by
  refine ⟨?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩ <;> decide +kernel
