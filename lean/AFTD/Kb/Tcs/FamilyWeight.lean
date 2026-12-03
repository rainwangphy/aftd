import AFTD.Prelude
import AFTD.Kb.Tcs.MinimalHittingSets

/-!
# family_weight

Topic: graphs   Node: 09869a33c821

Provenance: formalization of a published result. Source: arXiv:2612.00371 Section 2

For a type α with decidable equality, a natural number ℓ, and a finite family ℱ of finite subsets of α, family_weight ℓ ℱ is the sum over T ∈ minimal_hitting_sets ℱ of (ℓ : ℝ) ^ (- (T.card : ℤ)).
-/

/-- The weight W_ℓ(ℱ) of a family ℱ is the sum of ℓ^(-|T|) over all minimal hitting sets T of ℱ. -/
noncomputable def family_weight {α : Type*} [DecidableEq α] (ℓ : ℕ) (ℱ : Finset (Finset α)) : ℝ :=
  ∑ T ∈ minimal_hitting_sets ℱ, (ℓ : ℝ) ^ (- (T.card : ℤ))
