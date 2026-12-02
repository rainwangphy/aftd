import AFTD.Prelude

/-!
# two_direct_terminal_cut_may_require_multiple_centers_per_shore

Topic: graphs   Node: 72a741292975

Provenance: helper lemma.

An explicit four-center rank-three terminal incidence system satisfies every known three-copy partition inequality and has a valid cut, but no valid cut isolates a single center.
-/

open Finset
open scoped Classical

def op2092SingletonCross (a b : Bool) : ℕ := if a = b then 0 else 1
def op2092SingletonMismatch (a : Bool) (total red : ℕ) : ℕ := if a then total - red else red

def op2092SingletonValid (a b c d : Bool) (x : Fin 4) (y z : Fin 2) (w : Fin 3) : Prop :=
  ¬ (a = b ∧ b = c ∧ c = d) ∧
  op2092SingletonMismatch a 3 x.val + op2092SingletonMismatch a 1 z.val + op2092SingletonCross a b ≤ 2 ∧
  op2092SingletonMismatch b 2 w.val + op2092SingletonCross b a + op2092SingletonCross b c ≤ 2 ∧
  op2092SingletonMismatch c 1 y.val + op2092SingletonMismatch c 1 z.val + op2092SingletonMismatch c 2 w.val + op2092SingletonCross c b ≤ 2 ∧
  op2092SingletonMismatch d 3 x.val + op2092SingletonMismatch d 1 y.val + op2092SingletonMismatch d 1 z.val + op2092SingletonMismatch d 2 w.val ≤ 2

instance (a b c d : Bool) (x : Fin 4) (y z : Fin 2) (w : Fin 3) :
    Decidable (op2092SingletonValid a b c d x y z w) := by
  unfold op2092SingletonValid
  infer_instance

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem two_direct_terminal_cut_may_require_multiple_centers_per_shore :
    (∀ S : Finset (Fin 4), 2 ≤ S.card →
      3 * (3 * (if 0 ∈ S ∧ 3 ∈ S then 1 else 0) +
           (if 2 ∈ S ∧ 3 ∈ S then 1 else 0) +
           ((S ∩ {0, 2, 3}).card - 1) + 2 * ((S ∩ {1, 2, 3}).card - 1)) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) < 15 * (S.card - 1)) ∧
    (∀ f : Fin 4 → Fin 4,
      5 * ((Finset.univ.image f).card - 1) ≤
        3 * (if f 0 ≠ f 3 then 1 else 0) + (if f 2 ≠ f 3 then 1 else 0) +
        ((({0, 2, 3} : Finset (Fin 4)).image f).card - 1) +
        2 * ((({1, 2, 3} : Finset (Fin 4)).image f).card - 1) +
        3 * (if f 0 ≠ f 1 then 1 else 0) +
        3 * (if f 1 ≠ f 2 then 1 else 0)) ∧
    op2092SingletonValid true false false true ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ∧
    (∀ a b c d : Bool, ∀ x : Fin 4, ∀ y z : Fin 2, ∀ w : Fin 3,
      op2092SingletonValid a b c d x y z w →
        (if a then 1 else 0 : ℕ) + (if b then 1 else 0) +
        (if c then 1 else 0) + (if d then 1 else 0) = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
