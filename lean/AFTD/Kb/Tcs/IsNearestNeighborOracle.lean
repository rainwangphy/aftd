import AFTD.Prelude

/-!
# is_nearest_neighbor_oracle

Topic: learning   Node: 259115d74e8e

Provenance: formalization of a published result. Source: arXiv:2612.13902 Section 1

A function O : {0,1}^d → {0,1}^d is a nearest-neighbor oracle for a hidden subset H of {0,1}^d under adversarial tie-breaking if for every query q, O(q) is in H and minimizes the Hamming distance to q among all points in H.
-/

/-- A nearest-neighbor oracle for a hidden subset H of the Boolean hypercube under adversarial tie-breaking. -/
def is_nearest_neighbor_oracle {d : ℕ} (H : Finset (Fin d → Bool))
    (O : (Fin d → Bool) → (Fin d → Bool)) : Prop := ∀ q, O q ∈ H ∧ ∀ h ∈ H, hammingDist q (O q) ≤ hammingDist q h
