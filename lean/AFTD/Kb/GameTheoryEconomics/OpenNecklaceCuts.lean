import AFTD.Prelude

/-!
# open_necklace_cuts

Topic: fair_division   Node: 4d96eb01c376

Provenance: formalization of a published result. Source: arXiv:2612.09956 Definition 1.1

The number of cuts of a splitting σ : Fin n → Fin t of an open necklace of length n is the number of indices i < n - 1 such that bead i and bead i + 1 belong to different bundles.
-/

/-- The number of cuts of a t-splitting of an open necklace of length n, defined as the number of adjacent pairs assigned to different bundles. -/
def open_necklace_cuts {n t : ℕ} (σ : Fin n → Fin t) : ℕ := ((Finset.univ : Finset (Fin n)).filter (fun i =>
    if h : i.val + 1 < n then σ i ≠ σ ⟨i.val + 1, h⟩ else false)).card
