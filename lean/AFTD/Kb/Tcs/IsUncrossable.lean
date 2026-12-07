import AFTD.Prelude

/-!
# is_uncrossable

Topic: combinatorics   Node: 9d2f052dafde

Provenance: formalization of a published result. Source: arXiv:2612.07810, Definition 5.4

A family 𝓕 of finite subsets of a vertex type V is uncrossable if for all A, B ∈ 𝓕, either both A ∩ B and A ∪ B belong to 𝓕, or both A \ B and B \ A belong to 𝓕.
-/

/-- A family 𝓕 of shores is uncrossable if for all A, B ∈ 𝓕, either (A ∩ B ∈ 𝓕 ∧ A ∪ B ∈ 𝓕) or (A \ B ∈ 𝓕 ∧ B \ A ∈ 𝓕). -/
def is_uncrossable {V : Type*} [DecidableEq V] (𝓕 : Set (Finset V)) : Prop := ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, (A ∩ B ∈ 𝓕 ∧ A ∪ B ∈ 𝓕) ∨ (A \ B ∈ 𝓕 ∧ B \ A ∈ 𝓕)
