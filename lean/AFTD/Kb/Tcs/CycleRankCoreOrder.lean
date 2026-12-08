import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cycle_rank_core_order

Topic: graphs   Node: 0a44dd95f6ef

Provenance: formalization of a published result. Source: OP-3187; arXiv:2611.34295

For a natural number k, cycle_rank_core_order k is the smallest natural number p such that k ≤ (p - 1) * (p - 2) / 2 under natural number truncated subtraction and integer division.
-/

/-- Smallest natural number p such that k ≤ (p - 1) * (p - 2) / 2. -/
def cycle_rank_core_order (k : ℕ) : ℕ := Nat.find (⟨k + 3, by
    rw [Nat.le_div_iff_mul_le (by decide)]
    have h1 : k + 3 - 1 = k + 2 := by omega
    have h2 : k + 3 - 2 = k + 1 := by omega
    rw [h1, h2]
    nlinarith⟩ : ∃ p : ℕ, k ≤ (p - 1) * (p - 2) / 2)
