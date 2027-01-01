import AFTD.Prelude

/-!
# has_prime_or_one_odd_part

Topic: combinatorics   Node: 15cd41d14ea3

Provenance: formalization of a published result. Source: scout/2612-47194-radius-and-enumeration-of-modular-subset-sum-sets-near-powe.md

A positive integer $t$ has odd part 1 or prime if $t = 2^a$ for some $a \\ge 0$, or $t = 2^a p$ for some $a \\ge 0$ and odd prime $p$.
-/

/-- A positive integer t has odd part 1 or prime if t = 2^a or t = 2^a * p for an odd prime p. -/
def has_prime_or_one_odd_part (t : ℕ) : Prop :=
  ∃ a : ℕ, t = 2 ^ a ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ t = 2 ^ a * p
