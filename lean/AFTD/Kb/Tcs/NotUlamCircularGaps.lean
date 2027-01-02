import AFTD.Prelude

/-!
# not_ulam_circular_gaps

Topic: combinatorics   Node: 9618e72c3d55

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/circle-gaps.md. The auxiliary statement is not asserted by those papers.

It is false that for every n≥1 and three lists of subsets of n labels, each avoiding complementary pairs, at most one third of the divisions of a fixed cyclic order into three consecutive lists pass the three respective subset tests. Subsets use binary masks. Count each starting position and each ordered weak composition of n into three lengths once.
-/

namespace UCircleCheck
abbrev Masks := List ℕ

def admissible (n : ℕ) (a : Masks) : Bool :=
  a.all fun i => decide (i < 2^n) && !a.contains (2^n-1-i)

def arc (n s d : ℕ) : ℕ :=
  ((List.range d).map fun i => 2^((s+i)%n)).sum

def count (n : ℕ) (a b c : Masks) : ℕ :=
  ((List.range n).map fun s =>
    ((List.range (n+1)).map fun d =>
      ((List.range (n-d+1)).filter fun e =>
        a.contains (arc n s d) && b.contains (arc n (s+d) e) &&
          c.contains (arc n (s+d+e) (n-d-e))).length).sum).sum

def first : Masks := [0,4,8,16,6,12,24,48,14,28,56,30,60,31,62,61]
def second : Masks := [0,1,2,8,16,32,3,24,48,33,56,49,35,57,51,59]
def third : Masks := [0,1,2,4,32,3,6,12,33,7,14,35,15,39,55,47]
end UCircleCheck

set_option maxRecDepth 2500
set_option maxHeartbeats 500000
open UCircleCheck

theorem not_ulam_circular_gaps :
    ¬ (∀ (n : ℕ) (a b c : Masks), 1 ≤ n → admissible n a = true →
        admissible n b = true → admissible n c = true →
        6 * UCircleCheck.count n a b c ≤ n * (n+1) * (n+2)) := by
  intro h
  have k := h 6 UCircleCheck.first UCircleCheck.second UCircleCheck.third
    (by decide) (by decide) (by decide) (by decide)
  have e : UCircleCheck.count 6 UCircleCheck.first UCircleCheck.second UCircleCheck.third = 58 :=
    by decide +kernel
  rw [e] at k
  revert k
  decide
