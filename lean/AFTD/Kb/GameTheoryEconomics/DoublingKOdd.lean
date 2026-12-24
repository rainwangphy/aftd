import AFTD.Prelude

/-!
# doubling_k_odd

Topic: combinatorial_games   Node: a5b2aec55074

Provenance: formalization of a published result. Source: arXiv:2612.34504, Section 1.2

The number k_odd of odd fields in a distribution d is the number of indices m with d_m odd.
-/

/-- The number of odd fields in a token distribution d. -/
def doubling_k_odd {k : ℕ} (d : Fin k → ℕ) : ℕ := (Finset.univ.filter (fun m : Fin k => Odd (d m))).card
