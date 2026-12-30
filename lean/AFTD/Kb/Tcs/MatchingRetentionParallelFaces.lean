import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionTransferObstruction
import AFTD.Kb.Tcs.MatchingRetentionOmissionObstruction

/-!
# matching_retention_parallel_faces

Topic: combinatorics   Node: 59b065b6b81e

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Parallel faces in the power interpolation test, experiments 92555 and 92558.

In the stated six-site rank-two game the first power difference after dropping bit two uses ten columns before duplication and 22 rows. The high top 26 has complement 5 in the remaining cube. Only the face based at 16 with free bits 5 lies entirely in the row family.
-/

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
namespace Retain.OneFace
open Retain.Omissions Retain.Transfer
def Z : ℕ := 18445896320129235144
def lowWins := sectionAt 6 Z 2 0
def highWins := sectionAt 6 Z 2 1
def left := pair 5 lowWins highWins
def rows : ℕ :=
  let d := fill 5 lowWins highWins
  let e := fill 5 lowWins lowWins
  highWins &&& (full 5 ^^^
    (pair 5 lowWins d ||| (pair 5 highWins d &&& (full 5 ^^^ pair 5 lowWins e))))
def bases : List ℕ :=
  (List.range 32).filter fun x => (x &&& 5 == 0) &&
    [0,1,4,5].all fun y => rows.testBit (x ||| y)
end Retain.OneFace

open Retain.Omissions Retain.OneFace in
/-- In the stated six-site rank-two game the first power difference after dropping bit two uses ten columns before duplication and 22 rows. The high top 26 has complement 5 in the remaining cube. Only the face based at 16 with free bits 5 lies entirely in the row family. -/
theorem matching_retention_parallel_faces :
    expand 6 Z = Z ∧ Z &&& fill 6 Z Z = Z ∧
    pop 5 left = 10 ∧ left.testBit 26 = true ∧ pop 5 rows = 22 ∧ bases = [16] := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel
