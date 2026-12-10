import AFTD.Prelude

/-!
# firstPriceRevenueShortfallBound

Topic: mechanism_design   Node: fc74c498baae

Provenance: formalization of a published result. Source: scout/2612-11418-a-square-root-revenue-shortfall-in-first-price-auctions.md:116

The shortfall bound function h_M(u) is M - (max(sqrt(M) - sqrt(u), 0))^2, which equals 2*sqrt(M*u) - u for 0 <= u <= M and M for u >= M.
-/

/-- The revenue shortfall upper bound function h_M(u) = M - (sqrt M - sqrt u)_+^2. -/
noncomputable def firstPriceRevenueShortfallBound (M u : ℝ) : ℝ :=
  M - (max (Real.sqrt M - Real.sqrt u) 0) ^ 2
