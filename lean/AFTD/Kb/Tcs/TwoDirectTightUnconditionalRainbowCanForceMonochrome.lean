import AFTD.Prelude

/-!
# two_direct_tight_unconditional_rainbow_can_force_monochrome

Topic: graphs   Node: 51609a84b014

Provenance: helper lemma.

A tight terminal three-center system satisfies the three-copy partition bounds and has an ordinary valid nontrivial coloring, but if each direct edge costs both endpoints one error regardless of their colors, every valid coloring is monochromatic.
-/

open Finset
open scoped Classical

def op2092RainbowErr0 (c : Bool) (n x : ℕ) : ℕ := if c then n-x else x


set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem two_direct_tight_unconditional_rainbow_can_force_monochrome :
  (∀ S : Finset (Fin 3), 2 ≤ S.card →
      3 * (2 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
        3 * (if 0 ∈ S ∧ 2 ∈ S then 1 else 0)) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) < 15 * (S.card-1)) ∧
  (3 * 5 + 14 + 1 = 15 * (3 - 1)) ∧
  (∀ f : Fin 3 → Fin 3, 5 * ((Finset.univ.image f).card - 1) ≤
     5 * (if f 0 ≠ f 1 then 1 else 0) + 3 * (if f 0 ≠ f 2 then 1 else 0) +
     3 * (if f 1 ≠ f 2 then 1 else 0)) ∧
  (∀ (a b c : Bool) (x : Fin 3) (y : Fin 4),
      ¬ (a = b ∧ b = c) →
      (op2092RainbowErr0 a 2 x.val + op2092RainbowErr0 a 3 y.val + 1 ≤ 2 ∧
      op2092RainbowErr0 b 2 x.val + 2 ≤ 2 ∧
      op2092RainbowErr0 c 3 y.val + 1 ≤ 2) → False) ∧
  (op2092RainbowErr0 false 2 0 + op2092RainbowErr0 false 3 2 ≤ 2 ∧
   op2092RainbowErr0 false 2 0 + 1 ≤ 2 ∧ op2092RainbowErr0 true 3 2 + 1 ≤ 2) := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro a b c x y hn good
    have hx := x.isLt
    have hy := y.isLt
    cases a <;> cases b <;> cases c <;> simp_all [op2092RainbowErr0] <;> omega
  · norm_num [op2092RainbowErr0]
