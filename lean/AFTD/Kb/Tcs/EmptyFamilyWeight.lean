import AFTD.Prelude
import AFTD.Kb.Tcs.FamilyWeight
import AFTD.Kb.Tcs.HittingWeightEmpty

/-!
# empty_family_weight

Topic: graphs   Node: 0817cca23cf9

Provenance: helper lemma. arXiv:2612.00371 Section 2

For any type α with decidable equality and any natural number ℓ, the weight of the empty family ∅ of finite subsets of α satisfies family_weight ℓ ∅ = 1.
-/

/-- The empty family has weight 1. -/
theorem empty_family_weight {α : Type*} [DecidableEq α] (ℓ : ℕ) :
    family_weight (α := α) ℓ ∅ = 1 :=
  hitting_weight_empty ℓ
