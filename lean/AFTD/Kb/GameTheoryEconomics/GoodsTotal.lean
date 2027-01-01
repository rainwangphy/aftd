import AFTD.Prelude

/-!
# goods_total

Topic: fair_division   Node: ef8599854495

Provenance: formalization of a published result. Source: arXiv:2612.48210 Section 2

Given a natural number m, an additive valuation u : Fin m → ℝ, and a bundle S : Finset (Fin m), the total value of goods in S is the sum over all items o in S of max (u o) 0.
-/

/-- Total value of goods in bundle S under additive valuation u on Fin m. -/
def goods_total {m : ℕ} (u : Fin m → ℝ) (S : Finset (Fin m)) : ℝ := ∑ o ∈ S, max (u o) 0
