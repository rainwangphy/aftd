import AFTD.Prelude

/-!
# chores_total

Topic: fair_division   Node: 0a75e13fbc0a

Provenance: formalization of a published result. Source: arXiv:2612.48210 Section 2

Given a natural number m, an additive valuation u : Fin m → ℝ, and a bundle S : Finset (Fin m), the total cost of chores in S is the sum over all items o in S of max (-u o) 0.
-/

/-- Total cost of chores in bundle S under additive valuation u on Fin m. -/
def chores_total {m : ℕ} (u : Fin m → ℝ) (S : Finset (Fin m)) : ℝ := ∑ o ∈ S, max (-u o) 0
