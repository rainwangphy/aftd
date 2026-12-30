import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOmissionObstruction
import AFTD.Kb.Tcs.MatchingRetentionTransferObstruction
import AFTD.Kb.Tcs.MatchingRetentionSeparateGaps
import AFTD.Kb.Tcs.MatchingRetentionBlockerInfluenceObstruction

/-!
# matching_retention_trace_and_face_obstructions

Topic: combinatorics   Node: 7ca9b0a44af9

Provenance: helper lemma. IN-3515, OP-4566, arXiv:1801.05471 Conjecture 3. Two tests for replacing a rank-two cut count in traces4.md and interpolation.md. Experiments 90220, 90227, 90107.

On six sites an increasing family T of size 39 with no three disjoint wins contains a self-dual up-set I. The sizes of the disjoint occurrences of T with T and I with T are 8 and 7, whose mean exceeds 39 minus 32. Separately a ten-mask antipodal family on five sites has six directions supporting full faces, namely the empty set and every singleton. None of these directions belongs to the family.
-/

set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

namespace Retain.Loss

def traceGame := generated 6 [7,11,20,25,37,40,48]
def traceCore := generated 6 [25,28,37,40,48]

end Retain.Loss

namespace Retain.Loss
open Retain.Omissions

def antipodal : ℕ :=
  let t := ([3,9,11,12,13] : List ℕ).foldl (fun f e => f ||| (1 <<< e)) 0
  t ||| rev 5 t

lemma maskAnti : antipodal = 274479624 := by decide +kernel

/-- Retain the bases of faces having all the indicated free coordinates.
Each intersection requires both choices in one further coordinate. -/
def faceBases (n f d : ℕ) : ℕ :=
  (List.range n).foldl (fun t i =>
    if d.testBit i then (t &&& low n i) &&& (t >>> (1 <<< i)) else t) f

def directions (n f : ℕ) : ℕ :=
  (List.range (1 <<< n)).foldl (fun t d =>
    if faceBases n f d = 0 then t else t ||| (1 <<< d)) 0

end Retain.Loss

open Retain.Omissions Retain.Loss in
/-- On six sites an increasing family T of size 39 with no three disjoint wins contains a self-dual up-set I. The sizes of the disjoint occurrences of T with T and I with T are 8 and 7, whose mean exceeds 39 minus 32. Separately a ten-mask antipodal family on five sites has six directions supporting full faces, namely the empty set and every singleton. None of these directions belongs to the family. -/
theorem matching_retention_trace_and_face_obstructions :
    (expand 6 traceGame = traceGame ∧ expand 6 traceCore = traceCore ∧
      traceCore &&& traceGame = traceCore ∧
      traceCore = full 6 - rev 6 traceCore ∧
      pair 6 traceGame (pair 6 traceGame traceGame) = 0 ∧
      pop 6 traceGame = 39 ∧
      pop 6 (pair 6 traceGame traceGame) = 8 ∧
      pop 6 (pair 6 traceCore traceGame) = 7) ∧
    (rev 5 antipodal = antipodal ∧ pop 5 antipodal = 10 ∧
      directions 5 antipodal = ([0,1,2,4,8,16] : List ℕ).foldl
        (fun t d => t ||| (1 <<< d)) 0 ∧
      pop 5 (directions 5 antipodal) = 6 ∧
      antipodal &&& directions 5 antipodal = 0) := by
  refine ⟨?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · rw [maskAnti]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel
