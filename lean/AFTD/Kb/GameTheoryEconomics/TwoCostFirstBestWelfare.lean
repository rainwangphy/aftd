import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoCostSeller
import AFTD.Kb.GameTheoryEconomics.FiniteBuyerDist

/-!
# two_cost_first_best_welfare

Topic: mechanism_design   Node: 463de4502cfa

Provenance: formalization of a published result. Source: arXiv:2612.03036, Section 2 and Section 5

For a two-cost seller S and a finite buyer distribution G indexed by a finite type ι, two_cost_first_best_welfare S G is the expected first-best social welfare ∑ i, G.w i * (S.a * max (G.v i) S.c₁ + (1 - S.a) * max (G.v i) S.c₂).
-/

/-- First-best expected social welfare for a two-cost seller and a finite buyer distribution. -/
noncomputable def two_cost_first_best_welfare {ι : Type*} [Fintype ι] (S : TwoCostSeller) (G : FiniteBuyerDist ι) : ℝ :=
  ∑ i, G.w i * (S.a * max (G.v i) S.c₁ + (1 - S.a) * max (G.v i) S.c₂)
