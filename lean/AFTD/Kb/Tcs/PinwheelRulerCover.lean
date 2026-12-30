import AFTD.Prelude

/-!
# pinwheel_ruler_cover

Topic: combinatorics   Node: d018e42b0560

Provenance: formalization of a published result. Source: arXiv:2612.45509 Corollary 4.1

The ruler cover maps each slot t ∈ Fin (2^k - 1) to the agent in Fin k whose index is the 2-adic valuation of t + 1.
-/

/-- The ruler cover assigns each slot t to the agent whose index is the 2-adic valuation of t + 1. -/
def pinwheel_ruler_cover (k : ℕ) : Fin (2 ^ k - 1) → Fin k := fun t => ⟨padicValNat 2 (t.val + 1), by
  by_contra! h
  have hdvd : 2 ^ k ∣ t.val + 1 := dvd_trans (pow_dvd_pow 2 h) pow_padicValNat_dvd
  have hle : 2 ^ k ≤ t.val + 1 := Nat.le_of_dvd (by omega) hdvd
  have ht : t.val < 2 ^ k - 1 := t.isLt
  omega⟩
