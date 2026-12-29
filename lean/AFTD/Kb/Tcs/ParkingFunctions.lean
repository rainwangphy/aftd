import AFTD.Prelude

/-!
# parking_functions

Topic: combinatorics   Node: 76522868921e

Provenance: formalization of a published result. Source: arXiv:2612.42426, Section 1

The finset of parking functions of length n, which are words a : Fin n → ℕ with entries in {1, ..., n} whose non-decreasing rearrangement satisfies (a ∘ Tuple.sort a) i ≤ i.val + 1 for each i : Fin n.
-/

/-- The finset of parking functions of length n. -/
def parking_functions (n : ℕ) : Finset (Fin n → ℕ) := (Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 n)).filter
    (fun a => ∀ i : Fin n, a (Tuple.sort a i) ≤ i.val + 1)
