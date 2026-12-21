import AFTD.Prelude

/-!
# is_s_star_complemented

Topic: combinatorics   Node: 02a9c442e153

Provenance: formalization of a published result. Source: arXiv:2612.24373 Definition (lines 91-93)

A finite family F of finite subsets of a type alpha (F : Finset (Finset alpha)) is s-star-complemented if for every set E in F, there exists a set T of size at most s such that every set F' in F disjoint from E is not disjoint from T.
-/

/-- A family of subsets is s-star-complemented if the disjoint neighborhood of every member can be covered by at most s points. -/
def is_s_star_complemented {α : Type*} (s : ℕ) (ℱ : Finset (Finset α)) : Prop := ∀ E ∈ ℱ, ∃ T : Finset α, T.card ≤ s ∧ ∀ F ∈ ℱ, Disjoint F E → ¬ Disjoint T F
