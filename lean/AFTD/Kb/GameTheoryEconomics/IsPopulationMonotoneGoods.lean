import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GoodsUtility

/-!
# is_population_monotone_goods

Topic: fair_division   Node: 595a1462eb0b

Provenance: formalization of a published result. Source: arXiv:2612.50046 Section 2

An allocation rule f taking n agents (with NeZero n), m goods, and a utility matrix u is population-monotone for goods if for all n, m with NeZero n, and all nonnegative utility profiles u : Fin n → Fin m → ℝ and u' : Fin (n + 1) → Fin m → ℝ with u' i.castSucc g = u i g for all original agents i and goods g, every original agent i receives weakly less utility under f (n + 1) m u' than under f n m u.
-/

/-- Population-monotonicity for an indivisible goods allocation rule. -/
def is_population_monotone_goods
    (f : (n : ℕ) → [NeZero n] → (m : ℕ) → (Fin n → Fin m → ℝ) → (Fin m → Fin n)) : Prop :=
  ∀ (n m : ℕ) [NeZero n] (u : Fin n → Fin m → ℝ) (u' : Fin (n + 1) → Fin m → ℝ),
    (∀ i g, 0 ≤ u i g) →
    (∀ i g, 0 ≤ u' i g) →
    (∀ (i : Fin n) (g : Fin m), u' i.castSucc g = u i g) →
    ∀ i : Fin n, goods_utility u' (f (n + 1) m u') i.castSucc ≤ goods_utility u (f n m u) i
