import AFTD.Prelude

/-!
# is_blocker_cover

Topic: graphs   Node: 1df724d19600

Provenance: formalization of a published result. Source: arXiv:2612.46422 Section 2.2

Given a natural number k, a finite set of finite sets ranges over α, and a finite set of finite sets 𝒟 over α, is_blocker_cover k ranges 𝒟 asserts that every member H of 𝒟 has cardinality k and every set R in ranges contains some member H of 𝒟 as a subset.
-/

/-- Predicate that 𝒟 is a family of k-sets covering all ranges in ranges over a type α. -/
def is_blocker_cover {α : Type*} (k : ℕ) (ranges : Finset (Finset α)) (𝒟 : Finset (Finset α)) : Prop :=
  (∀ H ∈ 𝒟, H.card = k) ∧ (∀ R ∈ ranges, ∃ H ∈ 𝒟, H ⊆ R)
