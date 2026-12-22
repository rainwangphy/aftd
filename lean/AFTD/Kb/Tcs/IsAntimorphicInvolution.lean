import AFTD.Prelude

/-!
# is_antimorphic_involution

Topic: combinatorics   Node: 7ff2f07a4d57

Provenance: formalization of a published result. Source: arXiv:2612.29551 Section 2

A function θ on words over an alphabet is an antimorphic involution if θ(uv) = θ(v)θ(u) for all words u, v and θ(θ(u)) = u for all words u.
-/

/-- An antimorphic involution on words over an alphabet is an involution reversing the order of concatenation. -/
def is_antimorphic_involution {α : Type*} (θ : List α → List α) : Prop := (∀ u v : List α, θ (u ++ v) = θ v ++ θ u) ∧ Function.Involutive θ
