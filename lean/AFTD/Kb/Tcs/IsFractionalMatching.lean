import AFTD.Prelude

/-!
# is_fractional_matching

Topic: combinatorics   Node: 343ad00a20ad

Provenance: formalization of a published result. Source: arXiv:2204.09666

For a group G with decidable equality, finite subsets U₁, C, U₃ of G, and a weight function W : (G × G × G) → ℝ, is_fractional_matching U₁ C U₃ W states that W is supported on the tripartite edges E = {(u, c, w) ∈ U₁ ×ˢ (C ×ˢ U₃) | u * c = w}, is nonnegative on E, and has incident weight sum equal to 1 at every vertex u ∈ U₁, every vertex c ∈ C, and every vertex w ∈ U₃.
-/

/-- Predicate stating that W is a nonnegative fractional matching with sum 1 at every vertex of the tripartite hypergraph. -/
def is_fractional_matching {G : Type*} [Group G] [DecidableEq G] (U₁ C U₃ : Finset G) (W : (G × G × G) → ℝ) : Prop :=
  let E : Finset (G × G × G) := (U₁ ×ˢ (C ×ˢ U₃)).filter (fun ⟨u, c, w⟩ => u * c = w)
  (∀ e, e ∉ E → W e = 0) ∧
  (∀ e ∈ E, 0 ≤ W e) ∧
  (∀ u ∈ U₁, (∑ e ∈ E.filter (·.1 = u), W e) = 1) ∧
  (∀ c ∈ C, (∑ e ∈ E.filter (·.2.1 = c), W e) = 1) ∧
  (∀ w ∈ U₃, (∑ e ∈ E.filter (·.2.2 = w), W e) = 1)
