import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GoodsUtility

/-!
# is_resource_monotone_goods

Topic: fair_division   Node: 6d2086f39bbc

Provenance: formalization of a published result. Source: scout/2612-50046-monotonicity-in-the-fair-allocation-of-indivisible-goods.md:146

An allocation rule for indivisible goods among n agents is resource-monotone if for any non-negative valuation profiles u on m goods and u' on m + 1 goods such that u' restricted to the first m goods equals u, every agent receives at least as much utility under u' and the new allocation as under u and the old allocation.
-/

/-- An allocation rule is resource-monotone if adding an extra good does not decrease any agent's utility for non-negative valuations. -/
def is_resource_monotone_goods {n : ℕ}
    (f : (m : ℕ) → (Fin n → Fin m → ℝ) → (Fin m → Fin n)) : Prop :=
  ∀ (m : ℕ) (u : Fin n → Fin m → ℝ) (u' : Fin n → Fin (m + 1) → ℝ),
    (∀ i g, 0 ≤ u i g) →
    (∀ i g, 0 ≤ u' i g) →
    (∀ i g, u' i g.castSucc = u i g) →
    ∀ i : Fin n, goods_utility u (f m u) i ≤ goods_utility u' (f (m + 1) u') i
