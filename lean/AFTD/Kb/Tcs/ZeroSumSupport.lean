import AFTD.Prelude

/-!
# zero_sum_support

Topic: combinatorics   Node: 10c40d5750af

Provenance: formalization of a published result. Source: arXiv:2612.18349, Section II

For a type α equipped with addition, a zero element, and decidable equality, and given three finite subsets U, V, W : Finset α, zero_sum_support U V W is defined as the finite subset of triples (u, v, w) in U ×ˢ (V ×ˢ W) such that u + v + w = 0.
-/

/-- The zero-sum support E₀(U, V, W) of three finite sets U, V, W consists of all triples (u, v, w) in U × V × W summing to zero. -/
def zero_sum_support {α : Type*} [Add α] [Zero α] [DecidableEq α]
    (U V W : Finset α) : Finset (α × α × α) :=
  (U ×ˢ (V ×ˢ W)).filter (fun ⟨u, v, w⟩ => u + v + w = 0)
