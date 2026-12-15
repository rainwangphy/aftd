import AFTD.Prelude

/-!
# SymmetricTwoDesignIndexOne

Topic: graphs   Node: 0cf6203fa13c

Provenance: formalization of a published result. Source: scout/2612-17499-from-projective-planes-to-symmetric-designs-regular-k-geode.md:153

A structure `SymmetricTwoDesignIndexOne (P B : Type*) (k : ℕ)` parameterized by types P and B and natural number parameter k, bundling: an incidence relation `inc : P → B → Prop`; a field `card_points` asserting `Nat.card P = k * (k - 1) + 1`; a field `card_blocks` asserting `Nat.card B = k * (k - 1) + 1`; a field `block_size` asserting that for every block `b : B`, `Nat.card {p : P // inc p b} = k`; a field `point_degree` asserting that for every point `p : P`, `Nat.card {b : B // inc p b} = k`; and a field `pair_unique` asserting that for all points `p₁, p₂ : P` with `p₁ ≠ p₂`, there exists a unique block `b : B` such that `inc p₁ b ∧ inc p₂ b`.
-/

/-- A symmetric 2-(v, k, 1) balanced incomplete block design with block size k, modeled as an incidence structure on types P and B. -/
structure SymmetricTwoDesignIndexOne (P B : Type*) (k : ℕ) where
  inc : P → B → Prop
  card_points : Nat.card P = k * (k - 1) + 1
  card_blocks : Nat.card B = k * (k - 1) + 1
  block_size : ∀ b : B, Nat.card {p : P // inc p b} = k
  point_degree : ∀ p : P, Nat.card {b : B // inc p b} = k
  pair_unique : ∀ ⦃p₁ p₂ : P⦄, p₁ ≠ p₂ → ∃! b : B, inc p₁ b ∧ inc p₂ b
