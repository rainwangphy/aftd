import AFTD.Prelude

/-!
# quadratic_partition_gadget_gap_identity

Topic: combinatorics   Node: b0b86a7244c6

Provenance: helper lemma. arXiv:2612.10978, Section 3.1

For all natural numbers n, functions e : Fin n → ℕ, and natural numbers B, let the rational numbers σ = ∑ i : Fin n, (e i : ℚ)^2, L = 2 * (B : ℚ) * σ + 1, and K = σ * (L / 2 + (B : ℚ))^2. Then L^2 + σ * (L / 2 - (B : ℚ))^2 - K = L.
-/

open Finset in
/-- Gap identity for the quadratic Partition gadget: L^2 + σ(L/2 - B)^2 - K = L. -/
theorem quadratic_partition_gadget_gap_identity (n : ℕ) (e : Fin n → ℕ) (B : ℕ) :
    let σ : ℚ := ∑ i : Fin n, ((e i : ℚ) ^ 2)
    let L : ℚ := 2 * (B : ℚ) * σ + 1
    let K : ℚ := σ * (L / 2 + (B : ℚ)) ^ 2
    L ^ 2 + σ * (L / 2 - (B : ℚ)) ^ 2 - K = L := by
  intro σ L K
  dsimp [K, L]
  ring
