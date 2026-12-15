import AFTD.Prelude

/-!
# allocation_dist

Topic: fair_division   Node: 09419405bebf

Provenance: formalization of a published result. Source: arXiv:2612.18859, Section 2

The allocation distance d(A, B) between two allocations A, B of m goods among n agents is the number of goods whose assigned agent differs between A and B, which equals the Hamming distance between A and B.
-/

/-- The allocation distance d(A, B) between two allocations, given by the Hamming distance. -/
def allocation_dist {m n : ℕ} (A B : Fin m → Fin n) : ℕ := hammingDist A B
