import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoCostSeller

/-!
# two_cost_first_best_val

Topic: mechanism_design   Node: cb5d539a7d22

Provenance: formalization of a published result. Source: arXiv:2612.03036, Section 2 and Section 5.1

The first-best gains from trade for a two-cost seller S and buyer valuation v : ℝ, defined as max (v - S.c₁) 0 * S.a + max (v - S.c₂) 0 * (1 - S.a).
-/

/-- The first-best gains from trade for a two-cost seller S and buyer valuation v. -/
noncomputable def two_cost_first_best_val (S : TwoCostSeller) (v : ℝ) : ℝ := max (v - S.c₁) 0 * S.a + max (v - S.c₂) 0 * (1 - S.a)
