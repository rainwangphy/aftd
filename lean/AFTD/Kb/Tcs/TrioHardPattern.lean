import AFTD.Prelude

/-!
# trio_hard_pattern

Topic: combinatorics   Node: 272c962a4d73

Provenance: formalization of a published result. Source: arXiv:2612.25518, Definition 2.1. Zero-based list of length N+1.

For a list s of natural numbers let N be its length minus one in natural arithmetic. Write s[i] for s.getD i 0 (zero outside the list). A hard pattern has all the following properties. N is even and at least four. Every entry of s is at most two. The entries at 0, 1, N−1 and N all equal two. For every list index i with 1 ≤ i and i+1 < N, if s[i] = 2 then s[i+1] ≠ 2. There exists a list index i with 1 < i < N−1, i even and s[i] = 2.
-/

def trio_hard_pattern (s : List ℕ) : Prop :=
  let N := s.length - 1
  4 ≤ N ∧ N % 2 = 0 ∧ (∀ x ∈ s, x ≤ 2) ∧
  s.getD 0 0 = 2 ∧ s.getD 1 0 = 2 ∧ s.getD (N-1) 0 = 2 ∧ s.getD N 0 = 2 ∧
  (∀ i : Fin s.length, 1 ≤ i.val → i.val+1 < N →
    s.getD i.val 0 = 2 → s.getD (i.val+1) 0 ≠ 2) ∧
  ∃ i : Fin s.length, 1 < i.val ∧ i.val < N-1 ∧ i.val % 2 = 0 ∧ s.getD i.val 0 = 2
