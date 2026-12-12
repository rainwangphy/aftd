import AFTD.Prelude

/-!
# matching_threshold_tau

Topic: combinatorics   Node: 7c5611643925

Provenance: formalization of a published result. Source: arXiv:2612.17085 Section 4

Given natural numbers n and r and an explicit hypothesis h : 3 * r ≤ n, matching_threshold_tau n r h is the finite subset of Fin n defined as the image under i ↦ ⟨3 * i.val + 2, _⟩ of Finset.univ on Fin r.
-/

/-- The canonical threshold r-set with elements 3*i + 2 for 0 ≤ i < r. -/
def matching_threshold_tau (n r : ℕ) (h : 3 * r ≤ n) : Finset (Fin n) := Finset.image (fun i : Fin r => ⟨3 * i.val + 2, by
    have : 3 * i.val + 2 < 3 * r := by omega
    omega⟩) Finset.univ
