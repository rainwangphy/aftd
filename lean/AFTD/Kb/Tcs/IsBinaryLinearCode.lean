import AFTD.Prelude

/-!
# is_binary_linear_code

Topic: information   Node: a4a6fa0f2f8e

Provenance: formalization of a published result. Source: arXiv:2612.41005 Section III

A binary linear code of block length n, dimension k, and minimum distance at least d is a k-dimensional subspace of (ZMod 2)^n whose nonzero codewords have Hamming weight at least d.
-/

/-- A binary linear code of length n, dimension k, and minimum distance at least d is a k-dimensional subspace of (ZMod 2)^n in which every nonzero codeword has Hamming weight at least d. -/
def is_binary_linear_code (n k d : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  Module.finrank (ZMod 2) C = k ∧ ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c
