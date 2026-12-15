import AFTD.Prelude

/-!
# BoundedMemoryPolicy

Topic: online_algorithms   Node: c80136c97f60

Provenance: formalization of a published result. Source: arXiv:2612.18802, Sec. 7

For parameters n and B in Nat, BoundedMemoryPolicy n B is a structure consisting of an initial state init in Fin (2^B), a state transition function transition of type Fin (2^B) → Fin n → Fin n → NNReal → Fin (2^B) taking current state, arrival step in Fin n, item label in Fin n, and realized value in NNReal to the next state, an acceptance probability function accept of type Fin (2^B) → Fin n → Fin n → NNReal → ℝ, and proofs accept_nonneg that 0 ≤ accept s t i v and accept_le_one that accept s t i v ≤ 1 for all s, t, i, v.
-/

/-- A randomized online stopping policy with B bits of memory for n items. -/
structure BoundedMemoryPolicy (n B : ℕ) where
  init : Fin (2^B)
  transition : Fin (2^B) → Fin n → Fin n → NNReal → Fin (2^B)
  accept : Fin (2^B) → Fin n → Fin n → NNReal → ℝ
  accept_nonneg : ∀ s t i v, 0 ≤ accept s t i v
  accept_le_one : ∀ s t i v, accept s t i v ≤ 1
