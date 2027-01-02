import AFTD.Prelude
import AFTD.Kb.Tcs.NotUlamAdaptiveFixedGap

/-!
# not_ulam_joint_witness

Topic: combinatorics   Node: 7fcd887cf876

Provenance: original. Related work: OP-4544, IN-4040. Auxiliary question on common length three from arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. Relates ulam_mean_rank_spread and ulam_policy_rigidity. See state/campaigns/ulam_three_anticode/rank-game.md. The papers do not propose the simultaneous choice.

It is false that for every natural m and every list F of UAdaptiveTest.Order, if m>0, UAdaptiveTest.rowsOK m F = true, UAdaptiveTest.full F = true, UAdaptiveTest.allPeak m F = true and UJoint.pair m (UJoint.pays m F) = true, then UJoint.both m F = true. The rowsOK test requires distinct rows, each a List.Perm of List.range (m+2) with 0 before m+1. The full test checks that each pair of rows shares an ordered triple of labels belonging to the rows, all in List.range (m+2). The allPeak test asks for 12 times UAdaptiveTest.play starting at [0,m+1] to equal (m+3)! for every permutation of the m remaining labels. The pair test requires distinct x,y in List.range (m+2) with 3(m+3)|F|+2r(x)≤2(m+3)(m+2).descFactorial(m−1)+2r(y), with r summing List.idxOf over the rows. The both test asks for such x,y with 12 times UAdaptiveTest.play starting at [x,y] equal to (m+3)! for at least one permutation of the list left after erasing x and y.
-/

open UAdaptiveTest

namespace UJoint

def total (F : List Order) (x : ℕ) :=
  (F.map fun w => w.idxOf x).sum

def pays (m : ℕ) (F : List Order) (x y : ℕ) : Bool :=
  decide (3*(m+3)*F.length + 2*total F x ≤
    2*(m+3)*(m+2).descFactorial (m-1) + 2*total F y)

def pair (m : ℕ) (P : ℕ → ℕ → Bool) : Bool :=
  (List.range (m+2)).any fun x => (List.range (m+2)).any fun y => x != y && P x y

def both (m : ℕ) (F : List Order) : Bool :=
  pair m fun x y => pays m F x y &&
    (((List.range (m+2)).erase x).erase y).permutations'.any fun s =>
      decide (12 * play F s [x,y] = (m+3).factorial)

def family : List Order :=
  [[0,1,4,2,3],[0,1,4,3,2],[0,2,4,1,3],[0,2,4,3,1],[0,3,4,1,2],[0,3,4,2,1],
   [0,4,1,2,3],[0,4,1,3,2],[0,4,2,1,3],[0,4,2,3,1],[0,4,3,1,2],[0,4,3,2,1],
   [1,0,4,2,3],[1,0,4,3,2],[2,0,4,1,3],[2,0,4,3,1],[3,0,4,1,2],[3,0,4,2,1]]

end UJoint

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem not_ulam_joint_witness :
    ¬ (∀ (m : ℕ) (F : List UAdaptiveTest.Order), 0 < m → rowsOK m F = true →
        full F = true → allPeak m F = true → UJoint.pair m (UJoint.pays m F) = true →
        UJoint.both m F = true) := by
  intro h
  have h₁ : rowsOK 3 UJoint.family = true := by decide
  have h₂ : full UJoint.family = true := by decide
  have h₃ : allPeak 3 UJoint.family = true := by decide
  have h₄ : UJoint.pair 3 (UJoint.pays 3 UJoint.family) = true := by decide
  have h₅ : UJoint.both 3 UJoint.family = false := by decide
  exact Bool.false_ne_true (h₅.symm.trans (h 3 UJoint.family (by decide) h₁ h₂ h₃ h₄))
