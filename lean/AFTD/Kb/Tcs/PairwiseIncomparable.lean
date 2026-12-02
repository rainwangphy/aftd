import AFTD.Prelude

/-!
# pairwise_incomparable

Topic: combinatorics   Node: f739488ffc26

Provenance: formalization of a published result. Source: arXiv:2611.37859, Section 1

Given an explicit natural number k and a family 𝒜 : Fin k → Finset (Finset α) of finite collections of finite subsets of a type α, pairwise_incomparable k 𝒜 asserts that for all distinct indices i ≠ j in Fin k, and for every A ∈ 𝒜 i and B ∈ 𝒜 j, A is not a subset of B and B is not a subset of A.
-/

/-- A collection of k families of sets is pairwise incomparable if no set in one family contains or is contained in a set of another family. -/
def pairwise_incomparable (k : ℕ) {α : Type*} (𝒜 : Fin k → Finset (Finset α)) : Prop := ∀ (i j : Fin k), i ≠ j → ∀ A ∈ 𝒜 i, ∀ B ∈ 𝒜 j, ¬(A ⊆ B) ∧ ¬(B ⊆ A)
