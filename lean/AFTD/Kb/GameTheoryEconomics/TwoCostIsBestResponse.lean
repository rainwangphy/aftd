import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoCostSeller

/-!
# two_cost_is_best_response

Topic: mechanism_design   Node: c55e90c5c115

Provenance: formalization of a published result. Source: arXiv:2612.03036, Section 2 and Appendix E

For a two-cost seller S, reserve r : ℝ, buyer valuation v : ℝ, and offer o : Option ℝ, two_cost_is_best_response S r v o holds if o is allowed under r (meaning r ≤ p if o = some p) and for every allowed offer o' under r, the buyer's expected profit from o' at valuation v is at most the expected profit from o.
-/

/-- Predicate that an offer is an allowed best response under reserve r for buyer valuation v against a two-cost seller. -/
def two_cost_is_best_response (S : TwoCostSeller) (r : ℝ) (v : ℝ) (o : Option ℝ) : Prop :=
  (match o with | none => True | some p => r ≤ p) ∧
  ∀ o' : Option ℝ,
    (match o' with | none => True | some p => r ≤ p) →
    (match o' with
      | none => (0 : ℝ)
      | some p => (v - p) * (if p < S.c₁ then 0 else if p < S.c₂ then S.a else 1)) ≤
    (match o with
      | none => (0 : ℝ)
      | some p => (v - p) * (if p < S.c₁ then 0 else if p < S.c₂ then S.a else 1))
