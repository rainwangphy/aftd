import AFTD.Prelude

/-!
# SymmetricDesign

Topic: graphs   Node: f80dbd67175d

Provenance: formalization of a published result. Source: arXiv:2612.17499 Sec. 2.1

A structure `SymmetricDesign` parameterized by finite types `P` and `B` and a natural number `k`, bundling: an incidence relation `inc : P → B → Prop`, an instance `decInc : DecidableRel inc`, proofs `block_size` that every block has `k` incident points and `point_deg` that every point has `k` incident blocks, and `unique_block` that any two distinct points belong to a unique block.
-/

/-- A symmetric 2-(v, k, 1) balanced incomplete block design (projective plane). -/
structure SymmetricDesign (P B : Type*) [Fintype P] [Fintype B] (k : ℕ) where
  inc : P → B → Prop
  decInc : DecidableRel inc
  block_size : ∀ b : B, Fintype.card { p : P // inc p b } = k
  point_deg : ∀ p : P, Fintype.card { b : B // inc p b } = k
  unique_block : ∀ p₁ p₂ : P, p₁ ≠ p₂ → ∃! b : B, inc p₁ b ∧ inc p₂ b
