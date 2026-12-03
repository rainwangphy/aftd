import AFTD.Prelude
import AFTD.Kb.Tcs.MinimalHittingSets

/-!
# is_admissible_family

Topic: graphs   Node: 86fe1ff7973e

Provenance: formalization of a published result. Source: arXiv:2612.00371 Section 2

For a type α with decidable equality, a natural number ℓ, and a finite family ℱ of finite subsets of α, is_admissible_family ℓ ℱ asserts that every T ∈ minimal_hitting_sets ℱ satisfies ℓ ≤ T.card.
-/

/-- A family ℱ is admissible if every minimal hitting set has cardinality at least ℓ. -/
def is_admissible_family {α : Type*} [DecidableEq α] (ℓ : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  ∀ T ∈ minimal_hitting_sets ℱ, ℓ ≤ T.card
