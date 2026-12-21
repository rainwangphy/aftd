import AFTD.Prelude

/-!
# trio_left_peaked_core

Topic: combinatorics   Node: 5147abf9d9f9

Provenance: formalization of a published result. Source: arXiv:2612.25518, Sections 4.3 and B.3, left stripped core test on hard patterns. An odd peak before the first internal even peak e survives stripping exactly when it follows the first even 1 in that wing. Indeed P₀ is the last odd peak before that first even 1, or the last before e when there is no such 1.

For any list s of natural numbers let N be s.length minus one in natural arithmetic. Read entries with s.getD at the given zero-based index with default zero. There are indices i and j of s such that 1 < i < j < N−1, i is even with entry 1, j is odd with entry 2, and j is strictly smaller than every even index k with 1 < k < N−1 and entry 2. No hardness requirement is included in this predicate.
-/

def trio_left_peaked_core (s : List ℕ) : Prop :=
  let N := s.length - 1
  ∃ i j : Fin s.length, 1 < i.val ∧ i.val < j.val ∧ j.val < N-1 ∧
    i.val % 2 = 0 ∧ s.getD i.val 0 = 1 ∧ j.val % 2 = 1 ∧ s.getD j.val 0 = 2 ∧
    ∀ k : Fin s.length, 1 < k.val → k.val < N-1 → k.val % 2 = 0 →
      s.getD k.val 0 = 2 → j.val < k.val
