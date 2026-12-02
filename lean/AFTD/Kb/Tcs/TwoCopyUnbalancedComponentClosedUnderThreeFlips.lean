import AFTD.Prelude

/-!
# two_copy_unbalanced_component_closed_under_three_flips

Topic: graphs   Node: 21f80b1a5fc0

Provenance: helper lemma.

An explicit nonempty component of feasible unbalanced two-copy colorings remains closed under all simultaneous moves changing at most three center or leaf colors.
-/

open Finset
open scoped Classical

def op2092ThreeFlipRows : Fin 3 → Finset (Fin 8)
  | 0 => {0,1,2,3,4,5}
  | 1 => {3,4,5,6,7}
  | 2 => {0,1,2,3,6,7}

def op2092ThreeFlipValid (s : ℕ) : Prop :=
  (s.testBit 0 ≠ s.testBit 1 ∨ s.testBit 1 ≠ s.testBit 2) ∧
  ∀ i : Fin 3, ((op2092ThreeFlipRows i).filter
    (fun l => s.testBit i.val ≠ s.testBit (l.val + 3))).card ≤ 2

instance (s : ℕ) : Decidable (op2092ThreeFlipValid s) := by
  unfold op2092ThreeFlipValid
  infer_instance

def op2092ThreeFlipMask (i : Fin 12) : ℕ := if i.val = 11 then 0 else 2 ^ i.val
def op2092ThreeFlipComponent : Finset ℕ := {409,425,433,459,467,483}

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem two_copy_unbalanced_component_closed_under_three_flips :
  (∀ s ∈ op2092ThreeFlipComponent, op2092ThreeFlipValid s ∧
    ((s.testBit 0 ≠ s.testBit 1 ∧ s.testBit 7 = s.testBit 8) ∨
     (s.testBit 1 ≠ s.testBit 2 ∧ s.testBit 9 = s.testBit 10))) ∧
  (∀ s ∈ op2092ThreeFlipComponent, ∀ i j k : Fin 12,
    let t := s ^^^ op2092ThreeFlipMask i ^^^ op2092ThreeFlipMask j ^^^ op2092ThreeFlipMask k
    op2092ThreeFlipValid t → t ∈ op2092ThreeFlipComponent) := by
  constructor <;> decide
