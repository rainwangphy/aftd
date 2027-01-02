import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_disjoint_pair_orientation

Topic: combinatorics   Node: 80fa548f5d41

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

The following universal assertion is false. For all words p,q,r,s on Fin 4, suppose that p puts 0 before 1 and 2 before 3, and q puts 1 before 0 and 3 before 2. Suppose each of r and s has UBound.dist at most 1 from both p and q on Finset.univ. Assume that 0 precedes 1 in r iff 0 precedes 1 in s, and that UBound.dist r s Finset.univ ≤ 1. Then r = s.
-/

set_option maxHeartbeats 650000
open UBound Finset
namespace UOpposite4
def a : Word 4 := 1
def b : Word 4 := (Equiv.swap 0 1) * (Equiv.swap 2 3)
def c : Word 4 := Equiv.swap 2 3
def d : Word 4 := (Equiv.swap 1 2) * (Equiv.swap 1 3)

lemma near {p q : Word 4} (x : Fin 4) (h : Same p q (univ \ {x})) :
    UBound.dist p q univ ≤ 1 := by
  simpa using dist_le h
end UOpposite4

theorem not_ulam_disjoint_pair_orientation :
    ¬(∀ p q r s : Word 4,
      (pos p 0 < pos p 1 ∧ pos q 1 < pos q 0) →
      (pos p 2 < pos p 3 ∧ pos q 3 < pos q 2) →
      UBound.dist p r univ ≤ 1 → UBound.dist q r univ ≤ 1 →
      UBound.dist p s univ ≤ 1 → UBound.dist q s univ ≤ 1 →
      (pos r 0 < pos r 1 ↔ pos s 0 < pos s 1) →
      UBound.dist r s univ ≤ 1 → r = s) := by
  intro hyp
  have bad : UOpposite4.c = UOpposite4.d := hyp UOpposite4.a UOpposite4.b UOpposite4.c UOpposite4.d (by decide +kernel) (by decide +kernel)
    (UOpposite4.near 3 (by unfold Same; decide +kernel)) (UOpposite4.near 1 (by unfold Same; decide +kernel))
    (UOpposite4.near 3 (by unfold Same; decide +kernel)) (UOpposite4.near 1 (by unfold Same; decide +kernel))
    (by decide +kernel) (UOpposite4.near 1 (by unfold Same; decide +kernel))
  have eq := congrArg (fun p : Word 4 => p 1) bad
  exact (by decide +kernel : UOpposite4.c 1 ≠ UOpposite4.d 1) eq
