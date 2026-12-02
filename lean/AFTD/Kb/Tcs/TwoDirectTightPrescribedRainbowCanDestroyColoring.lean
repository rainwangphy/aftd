import AFTD.Prelude

/-!
# two_direct_tight_prescribed_rainbow_can_destroy_coloring

Topic: graphs   Node: 740b28e77ec9

Provenance: helper lemma.

A tight terminal three-center system has an ordinary nontrivial cut, but no such cut survives if one specified direct edge always charges both endpoints regardless of their colors.
-/

open Finset
open scoped Classical

def op2092OneRainbowErr (c : Bool) (n x : ℕ) : ℕ := if c then n-x else x

theorem two_direct_tight_prescribed_rainbow_can_destroy_coloring :
  (∀ S : Finset (Fin 3), 2 ≤ S.card →
      3 * (2 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
        3 * (if 0 ∈ S ∧ 2 ∈ S then 1 else 0)) +
      7 * (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) +
      7 * (if 1 ∈ S ∧ 2 ∈ S then 1 else 0) < 15 * (S.card-1)) ∧
  (3 * 5 + 14 + 1 = 15 * (3 - 1)) ∧
  (∀ (a b c : Bool) (x : Fin 3) (y : Fin 4),
    ¬ (a=b ∧ b=c) →
    (op2092OneRainbowErr a 2 x.val + op2092OneRainbowErr a 3 y.val + 1 ≤ 2 ∧
     op2092OneRainbowErr b 2 x.val + 1 + (if b=c then 0 else 1) ≤ 2 ∧
     op2092OneRainbowErr c 3 y.val + (if b=c then 0 else 1) ≤ 2) → False) ∧
  (op2092OneRainbowErr false 2 0 + op2092OneRainbowErr false 3 2 ≤ 2 ∧
   op2092OneRainbowErr false 2 0 + 1 ≤ 2 ∧ op2092OneRainbowErr true 3 2 + 1 ≤ 2) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · decide
  · intro a b c x y hn good
    have hx := x.isLt
    have hy := y.isLt
    cases a <;> cases b <;> cases c <;> simp_all [op2092OneRainbowErr] <;> omega
  · norm_num [op2092OneRainbowErr]
