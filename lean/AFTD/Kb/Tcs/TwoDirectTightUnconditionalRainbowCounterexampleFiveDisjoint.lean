import AFTD.Prelude

/-!
# two_direct_tight_unconditional_rainbow_counterexample_five_disjoint

Topic: graphs   Node: db4ff0cb13f2

Provenance: helper lemma.

An explicit tight terminal two-edge incidence system on 5 centers has no nontrivial coloring when every direct edge charges both endpoints even if they have the same color.
-/

open Finset
open scoped Classical

def op2092RainbowErr4 (c : Bool) (n x : ℕ) : ℕ := if c then n-x else x

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem two_direct_tight_unconditional_rainbow_counterexample_five_disjoint :
  (∀ S : Finset (Fin 5), 2 ≤ S.card →
      3 * (2 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
        4 * (if 0 ∈ S ∧ 2 ∈ S then 1 else 0) +
        2 * (if 0 ∈ S ∧ 3 ∈ S then 1 else 0) +
        4 * (if 0 ∈ S ∧ 4 ∈ S then 1 else 0) +
        2 * (if 1 ∈ S ∧ 3 ∈ S then 1 else 0) +
        1 * (if 3 ∈ S ∧ 4 ∈ S then 1 else 0)) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 2 ∈ S ∧ 3 ∈ S then 1 else 0) < 15 * (S.card-1)) ∧
  (3 * 15 + 14 + 1 = 15 * (5 - 1)) ∧
  (∀ (a b c d e : Bool) (x : Fin 3) (y : Fin 5) (z : Fin 3) (u : Fin 5) (v : Fin 3) (w : Fin 2),
      ¬ (a = b ∧ b = c ∧ c = d ∧ d = e) →
      (op2092RainbowErr4 a 2 x.val + op2092RainbowErr4 a 4 y.val + op2092RainbowErr4 a 2 z.val + op2092RainbowErr4 a 4 u.val + 1 ≤ 2 ∧
      op2092RainbowErr4 b 2 x.val + op2092RainbowErr4 b 2 v.val + 1 ≤ 2 ∧
      op2092RainbowErr4 c 4 y.val + 1 ≤ 2 ∧
      op2092RainbowErr4 d 2 z.val + op2092RainbowErr4 d 2 v.val + op2092RainbowErr4 d 1 w.val + 1 ≤ 2 ∧
      op2092RainbowErr4 e 4 u.val + op2092RainbowErr4 e 1 w.val + 0 ≤ 2) → False) := by
  refine ⟨?_, by decide, ?_⟩
  · decide
  · intro a b c d e x y z u v w hn good
    have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    have hu := u.isLt
    have hv := v.isLt
    have hw := w.isLt
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all [op2092RainbowErr4] <;> omega
