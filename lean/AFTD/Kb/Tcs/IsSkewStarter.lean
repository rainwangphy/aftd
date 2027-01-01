import AFTD.Prelude

/-!
# is_skew_starter

Topic: combinatorics   Node: 1f8494a3d3d2

Provenance: formalization of a published result. Source: arXiv:2612.48446 Section 1

A set S of unordered pairs of elements of the integers modulo v is a skew starter if: each pair consists of two distinct nonzero elements; the pairs in S partition the nonzero elements; for every nonzero difference d, exactly one pair in S has difference d; and for every nonzero sum s, exactly one pair in S has sum equal to s or -s.
-/

/-- A skew starter in the cyclic group of integers modulo v. -/
def is_skew_starter (v : ℕ) (S : Finset (Sym2 (ZMod v))) : Prop :=
  (∀ p ∈ S, ¬ p.IsDiag) ∧
  (∀ p ∈ S, (0 : ZMod v) ∉ p) ∧
  (∀ x : ZMod v, x ≠ 0 → ∃! p ∈ S, x ∈ p) ∧
  (∀ d : ZMod v, d ≠ 0 → ∃! p ∈ S, ∃ x y : ZMod v, p = s(x, y) ∧ x - y = d) ∧
  (∀ s : ZMod v, s ≠ 0 → ∃! p ∈ S, ∃ x y : ZMod v, p = s(x, y) ∧ (x + y = s ∨ -(x + y) = s))
