import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteSellerDist

/-!
# finite_seller_cdf

Topic: mechanism_design   Node: 78d12887357e

Provenance: formalization of a published result. Source: arXiv:2612.03036:323

The cumulative distribution function of a finite seller distribution S evaluated at price p, defined as the sum of probabilities f j for all costs c j ≤ p.
-/

/-- Cumulative distribution function of a finite seller distribution. -/
noncomputable def finite_seller_cdf {κ : Type*} [Fintype κ] (S : FiniteSellerDist κ) (p : ℝ) : ℝ := ∑ j, if S.c j ≤ p then S.f j else 0
