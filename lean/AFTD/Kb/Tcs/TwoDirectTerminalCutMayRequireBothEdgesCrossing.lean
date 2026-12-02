import AFTD.Prelude

/-!
# two_direct_terminal_cut_may_require_both_edges_crossing

Topic: graphs   Node: 796e51d80b4a

Provenance: helper lemma.

An explicit four-center rank-two terminal incidence system satisfies every known three-copy partition inequality and has a valid cut, but every valid cut crosses both direct edges.
-/

open Finset
open scoped Classical

def op2092Cross (a b : Bool) : ℕ := if a = b then 0 else 1
def op2092Mismatch (a : Bool) (total red : ℕ) : ℕ := if a then total - red else red

def op2092Valid (a b c d : Bool) (x : Fin 5) (y : Fin 3) (z : Fin 5) : Prop :=
  ¬ (a = b ∧ b = c ∧ c = d) ∧
  op2092Mismatch a 4 x.val + op2092Cross a b ≤ 2 ∧
  op2092Mismatch b 2 y.val + op2092Cross b a + op2092Cross b c ≤ 2 ∧
  op2092Mismatch c 4 z.val + op2092Cross c b ≤ 2 ∧
  op2092Mismatch d 4 x.val + op2092Mismatch d 2 y.val + op2092Mismatch d 4 z.val ≤ 2

instance (a b c d : Bool) (x : Fin 5) (y : Fin 3) (z : Fin 5) :
    Decidable (op2092Valid a b c d x y z) := by
  unfold op2092Valid
  infer_instance

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem two_direct_terminal_cut_may_require_both_edges_crossing :
    (∀ S : Finset (Fin 4), 2 ≤ S.card →
      3 * (4 * (if 0 ∈ S ∧ 3 ∈ S then 1 else 0) +
           2 * (if 1 ∈ S ∧ 3 ∈ S then 1 else 0) +
           4 * (if 2 ∈ S ∧ 3 ∈ S then 1 else 0)) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) < 15 * (S.card - 1)) ∧
    (∀ f : Fin 4 → Fin 4,
      5 * ((Finset.univ.image f).card - 1) ≤
        4 * (if f 0 ≠ f 3 then 1 else 0) +
        2 * (if f 1 ≠ f 3 then 1 else 0) +
        4 * (if f 2 ≠ f 3 then 1 else 0) +
        3 * (if f 0 ≠ f 1 then 1 else 0) +
        3 * (if f 1 ≠ f 2 then 1 else 0)) ∧
    op2092Valid true false true true ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ ∧
    (∀ a b c d : Bool, ∀ x : Fin 5, ∀ y : Fin 3, ∀ z : Fin 5,
      op2092Valid a b c d x y z → op2092Cross a b = 1 ∧ op2092Cross b c = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
