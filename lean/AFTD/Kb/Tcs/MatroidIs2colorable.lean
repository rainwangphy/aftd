import AFTD.Prelude

/-!
# matroid_is_2colorable

Topic: combinatorics   Node: f26105cc457e

Provenance: formalization of a published result. Source: arXiv:2612.26857 Sec. 1

A subset $S$ of the ground set of a matroid $M$ is 2-colorable if it can be partitioned into two independent sets of $M$.
-/

/-- A set S is 2-colorable in a matroid M if it can be partitioned into two independent sets. -/
def matroid_is_2colorable {α : Type*} (M : Matroid α) (S : Set α) : Prop := ∃ I₁ I₂ : Set α, I₁ ∪ I₂ = S ∧ Disjoint I₁ I₂ ∧ M.Indep I₁ ∧ M.Indep I₂
