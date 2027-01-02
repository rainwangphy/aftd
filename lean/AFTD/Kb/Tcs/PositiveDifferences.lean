import AFTD.Prelude

/-!
# positive_differences

Topic: combinatorics   Node: cd7106e0c31d

Provenance: formalization of a published result. Source: arXiv:2612.41784 Sec. 4

The set of positive differences of a finite subset B of the natural numbers is the set of all a - b for pairs (a, b) in B with b < a.
-/

/-- The set of positive differences {a - b : a, b ∈ B, b < a} of a finite set of natural numbers. -/
def positive_differences (B : Finset ℕ) : Finset ℕ := ((B ×ˢ B).filter (fun p => p.2 < p.1)).image (fun p => p.1 - p.2)
