import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoCostSeller
import AFTD.Kb.GameTheoryEconomics.FiniteBuyerDist

/-!
# two_cost_reserve_welfare

Topic: mechanism_design   Node: c5ea49613f74

Provenance: formalization of a published result. Source: arXiv:2612.03036, Section 2 and Section 5

For a two-cost seller S, a finite buyer distribution G indexed by a finite type ι, and an offer strategy profile strat : ι → Option ℝ, two_cost_reserve_welfare S G strat is the expected social welfare ∑ i, G.w i * offer_welfare, where the welfare for offer strat i is S.a * S.c₁ + (1 - S.a) * S.c₂ if staying out or offering below S.c₁, S.a * G.v i + (1 - S.a) * S.c₂ if offering in [S.c₁, S.c₂), and G.v i if offering at least S.c₂.
-/

/-- Expected social welfare under a reserve and strategy profile for a finite buyer distribution. -/
noncomputable def two_cost_reserve_welfare {ι : Type*} [Fintype ι] (S : TwoCostSeller) (G : FiniteBuyerDist ι) (strat : ι → Option ℝ) : ℝ :=
  ∑ i, G.w i * (match strat i with
    | none => S.a * S.c₁ + (1 - S.a) * S.c₂
    | some p =>
      if p < S.c₁ then S.a * S.c₁ + (1 - S.a) * S.c₂
      else if p < S.c₂ then S.a * G.v i + (1 - S.a) * S.c₂
      else G.v i)
