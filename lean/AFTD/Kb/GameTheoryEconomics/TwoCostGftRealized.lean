import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoCostSeller

/-!
# two_cost_gft_realized

Topic: mechanism_design   Node: ef2b82979fcc

Provenance: formalization of a published result. Source: arXiv:2612.03036, Section 2 and Section 5.1

The realized gains from trade for a two-cost seller S, buyer valuation v : ℝ, and offer o : Option ℝ, defined as 0 if o is none or if the offer price p is strictly less than S.c₁, (v - S.c₁) * S.a if S.c₁ ≤ p < S.c₂, and (v - S.c₁) * S.a + (v - S.c₂) * (1 - S.a) if S.c₂ ≤ p.
-/

/-- The realized gains from trade for a two-cost seller S and buyer valuation v under an offer o. -/
noncomputable def two_cost_gft_realized (S : TwoCostSeller) (v : ℝ) (o : Option ℝ) : ℝ := match o with
  | none => 0
  | some p =>
    if p < S.c₁ then 0
    else if p < S.c₂ then (v - S.c₁) * S.a
    else (v - S.c₁) * S.a + (v - S.c₂) * (1 - S.a)
