import AFTD.Prelude

/-!
# max_chore_inside

Topic: fair_division   Node: ef0b9ce800a5

Provenance: formalization of a published result. Source: arXiv:2612.48210 Section 2

For a natural number m, valuation u : Fin m → ℝ, and bundle S : Finset (Fin m), max_chore_inside u S is the fold of max with base 0 over S applied to (fun o => -u o), equal to the maximum of {0} ∪ {-u(o) | o ∈ S}.
-/

/-- Maximum cost of a chore inside bundle S (0 if none exists). -/
def max_chore_inside {m : ℕ} (u : Fin m → ℝ) (S : Finset (Fin m)) : ℝ := S.fold max 0 (fun o => -u o)
