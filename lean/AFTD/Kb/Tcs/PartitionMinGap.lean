import AFTD.Prelude

/-!
# partitionMinGap

Topic: combinatorics   Node: 7e849f53a49f

Provenance: formalization of a published result. Source: arXiv:2612.01900 Section 1

The minimum gap partitionMinGap k λ of a partition λ : Fin k → ℕ is the minimum of λ i - λ (i + 1) over all 0 ≤ i < k - 1 when 2 ≤ k, and 0 otherwise.
-/

/-- The minimum gap between consecutive parts of a partition. -/
def partitionMinGap (k : ℕ) (lam : Fin k → ℕ) : ℕ := if h : 0 < k - 1 then have : Nonempty (Fin (k - 1)) := ⟨⟨0, h⟩⟩; Finset.inf' (Finset.univ : Finset (Fin (k - 1))) Finset.univ_nonempty (fun i => lam ⟨i.val, by omega⟩ - lam ⟨i.val + 1, by omega⟩) else 0
