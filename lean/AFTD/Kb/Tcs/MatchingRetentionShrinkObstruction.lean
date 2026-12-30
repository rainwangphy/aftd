import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOmissionObstruction
import AFTD.Kb.Tcs.MatchingRetentionTransferObstruction
import AFTD.Kb.Tcs.MatchingRetentionSeparateGaps

/-!
# matching_retention_shrink_obstruction

Topic: combinatorics   Node: 479e136f168e

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Limit of the contraction comparison in matching_retention_step_of_shared_sites, experiments 93254 and 93261–93262.

On six sites a family with nine tops has rank two and power gap six. Shrinking the edges at any site except bit two permits three disjoint edges. At bit two the shrunken family still has rank two, but its gap four exceeds the raw deletion difference six minus three. All sections are given by truth tables indexed by subset masks.
-/

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000
namespace Retain.ContractionTest
open Retain.Omissions Retain.Transfer
def family : ℕ := 18441958779775527048
def contracted (i : ℕ) : ℕ := sectionAt 6 family i 1
def deleted (i : ℕ) : ℕ := sectionAt 6 family i 0
def triple (n f : ℕ) := pair n f (pair n f f)
end Retain.ContractionTest

open Retain.Omissions Retain.Excess Retain.ContractionTest in
/-- On six sites a family with nine tops has rank two and power gap six. Shrinking the edges at any site except bit two permits three disjoint edges. At bit two the shrunken family still has rank two, but its gap four exceeds the raw deletion difference six minus three. All sections are given by truth tables indexed by subset masks. -/
theorem matching_retention_shrink_obstruction :
    expand 6 family = family ∧ family % 2 = 0 ∧
    pop 6 (pair 6 family family) = 9 ∧ triple 6 family = 0 ∧ eta 6 family = 6 ∧
    (∀ i : Fin 6, contracted i.val % 2 = 0 ∧ (triple 5 (contracted i.val) = 0 ↔ i.val = 2)) ∧
    pop 5 (pair 5 (contracted 2) (contracted 2)) = 6 ∧
    pop 5 (pair 5 (deleted 2) (deleted 2)) = 4 ∧
    eta 5 (deleted 2) = 3 ∧ eta 5 (contracted 2) = 4 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
