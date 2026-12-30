import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionTransferObstruction
import AFTD.Kb.Tcs.MatchingRetentionOmissionObstruction

/-!
# matching_retention_separate_gaps

Topic: combinatorics   Node: 56f0781e2001

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Separate cut and power gaps and candidate corrections, experiments 92476, 92480 and 92505.

For two intersecting color classes on five sites the first power gap is three and each reflected cut gap is one. Dropping bit two yields two and zero. On another five-site family a dummy site has zero power increment but greedy saturation in each distinct color order gives score 28 out of 32.
-/

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
namespace Retain.Excess
open Retain.Omissions Retain.Transfer
def eta (n p : ℕ) : ℤ :=
  (pop n p : ℤ) - pop n (pair n p (fill n p p)) - 2 * pop n (pair n p p)
def gap (n a b : ℕ) : ℤ :=
  (pop n (a &&& rev n b) : ℤ) - pop n (pair n a b)
def L : ℕ := 4008609920
def R : ℕ := 3972590792
def L' := sectionAt 5 L 2 0
def R' := sectionAt 5 R 2 0
def P5 : ℕ := 4294477960
def Q5 : ℕ := 4294967022
def dummy (p : ℕ) := p ||| (p <<< 32)
end Retain.Excess

open Retain.Omissions Retain.Excess in
/-- For two intersecting color classes on five sites the first power gap is three and each reflected cut gap is one. Dropping bit two yields two and zero. On another five-site family a dummy site has zero power increment but greedy saturation in each distinct color order gives score 28 out of 32. -/
theorem matching_retention_separate_gaps :
    (expand 5 L = L ∧ expand 5 R = R ∧ pair 5 L L = 0 ∧ pair 5 R R = 0 ∧
      eta 5 (L ||| R) = 3 ∧ gap 5 L R = 1 ∧
      eta 4 (L' ||| R') = 2 ∧ gap 4 L' R' = 0) ∧
    (expand 5 P5 = P5 ∧ Q5 = fill 5 P5 P5 ∧ P5 &&& Q5 = P5 ∧
      eta 6 (dummy P5) = eta 5 P5 ∧
      greedy 5 P5 P5 Q5 = 28 ∧ greedy 5 P5 Q5 P5 = 28 ∧ greedy 5 Q5 P5 P5 = 28) := by
  constructor <;> repeat' first | apply And.intro | decide +kernel
