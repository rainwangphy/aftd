import AFTD.Prelude
import AFTD.Kb.Tcs.MinimalHittingSets

/-!
# is_completion

Topic: graphs   Node: bfe8d47d5354

Provenance: formalization of a published result. Source: arXiv:2612.00371 Section 2

For a type α with decidable equality, a natural number ℓ, a finite family ℱ of finite subsets of α, and a finite family 𝒞 of finite subsets of α, is_completion ℓ ℱ 𝒞 asserts that every C ∈ 𝒞 has C.card = ℓ and for every T ∈ minimal_hitting_sets ℱ there exists C ∈ 𝒞 with C ⊆ T.
-/

/-- A family 𝒞 of ℓ-sets is a completion of ℱ if every minimal hitting set of ℱ contains a member of 𝒞. -/
def is_completion {α : Type*} [DecidableEq α] (ℓ : ℕ) (ℱ : Finset (Finset α)) (𝒞 : Finset (Finset α)) : Prop :=
  (∀ C ∈ 𝒞, C.card = ℓ) ∧ ∀ T ∈ minimal_hitting_sets ℱ, ∃ C ∈ 𝒞, C ⊆ T
