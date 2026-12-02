import AFTD.Prelude

/-!
# two_direct_tight_unconditional_rainbow_counterexample_four_disjoint

Topic: graphs   Node: 48ba1624a5a3

Provenance: helper lemma.

An explicit tight terminal two-edge incidence system on 4 centers has no nontrivial coloring when every direct edge charges both endpoints even if they have the same color.
-/

open Finset
open scoped Classical

def op2092RainbowErr2 (c : Bool) (n x : ℕ) : ℕ := if c then n-x else x

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem two_direct_tight_unconditional_rainbow_counterexample_four_disjoint :
  (∀ S : Finset (Fin 4), 2 ≤ S.card →
      3 * (2 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
        3 * (if 0 ∈ S ∧ 2 ∈ S then 1 else 0) +
        2 * (if 0 ∈ S ∧ 3 ∈ S then 1 else 0) +
        1 * (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) +
        2 * (if 1 ∈ S ∧ 3 ∈ S then 1 else 0)) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 2 ∈ S ∧ 3 ∈ S then 1 else 0) < 15 * (S.card-1)) ∧
  (3 * 10 + 14 + 1 = 15 * (4 - 1)) ∧
  (∀ (a b c d : Bool) (x : Fin 3) (y : Fin 4) (z : Fin 3) (u : Fin 2) (v : Fin 3),
      ¬ (a = b ∧ b = c ∧ c = d) →
      (op2092RainbowErr2 a 2 x.val + op2092RainbowErr2 a 3 y.val + op2092RainbowErr2 a 2 z.val + 1 ≤ 2 ∧
      op2092RainbowErr2 b 2 x.val + op2092RainbowErr2 b 1 u.val + op2092RainbowErr2 b 2 v.val + 1 ≤ 2 ∧
      op2092RainbowErr2 c 3 y.val + op2092RainbowErr2 c 1 u.val + 1 ≤ 2 ∧
      op2092RainbowErr2 d 2 z.val + op2092RainbowErr2 d 2 v.val + 1 ≤ 2) → False) := by
  refine ⟨?_, by decide, ?_⟩
  · decide
  · intro a b c d x y z u v hn good
    have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    have hu := u.isLt
    have hv := v.isLt
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [op2092RainbowErr2] <;> omega
