import AFTD.Prelude

/-!
# two_direct_tight_terminal_can_have_all_augmented_degrees_six

Topic: graphs   Node: dce3bf8cf713

Provenance: helper lemma.

A tight terminal system with two adjacent direct edges can have all three augmented row degrees equal to six.
-/

open Finset
open scoped Classical

def op2092TightSixRows : Fin 3 → Finset (Fin 5)
  | 0 => {0,2,3,4}
  | 1 => {0,1}
  | 2 => {1,2,3,4}

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem two_direct_tight_terminal_can_have_all_augmented_degrees_six :
  (∀ S : Finset (Fin 3), 2 ≤ S.card →
    3 * (∑ i ∈ S, (op2092TightSixRows i).card) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) <
    3 * (S.biUnion op2092TightSixRows).card + 15 * (S.card - 1)) ∧
  (3 * (∑ i : Fin 3, (op2092TightSixRows i).card) + 14 + 1 =
    3 * ((Finset.univ : Finset (Fin 3)).biUnion op2092TightSixRows).card + 15 * (3 - 1)) ∧
  (∀ v : Fin 3, (op2092TightSixRows v).card +
      2 * (if v = 0 ∨ v = 1 then 1 else 0) +
      2 * (if v = 1 ∨ v = 2 then 1 else 0) = 6) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide
