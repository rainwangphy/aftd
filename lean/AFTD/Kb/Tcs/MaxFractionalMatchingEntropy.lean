import AFTD.Prelude

/-!
# max_fractional_matching_entropy

Topic: combinatorics   Node: 09ae2bdab82d

Provenance: formalization of a published result. Source: arXiv:2204.09666

For a group G with decidable equality and finite subsets U₁, C, U₃ of G, max_fractional_matching_entropy U₁ C U₃ is the supremum over all weight functions W : (G × G × G) → ℝ of the entropy -∑ e ∈ E, W e * Real.log (W e), where W is nonnegative, supported on E = {(u, c, w) ∈ U₁ ×ˢ (C ×ˢ U₃) | u * c = w}, and has incident weight sum equal to 1 at each vertex of U₁, C, and U₃.
-/

/-- Maximum entropy of a fractional matching on the tripartite hypergraph with parts U₁, C, U₃. -/
noncomputable def max_fractional_matching_entropy {G : Type*} [Group G] [DecidableEq G] (U₁ C U₃ : Finset G) : ℝ :=
  let E : Finset (G × G × G) := (U₁ ×ˢ (C ×ˢ U₃)).filter (fun ⟨u, c, w⟩ => u * c = w)
  let is_fm := fun W : (G × G × G) → ℝ =>
    (∀ e, e ∉ E → W e = 0) ∧
    (∀ e ∈ E, 0 ≤ W e) ∧
    (∀ u ∈ U₁, (∑ e ∈ E.filter (·.1 = u), W e) = 1) ∧
    (∀ c ∈ C, (∑ e ∈ E.filter (·.2.1 = c), W e) = 1) ∧
    (∀ w ∈ U₃, (∑ e ∈ E.filter (·.2.2 = w), W e) = 1)
  sSup { (- (∑ e ∈ E, W e * Real.log (W e)) : ℝ) | (W : (G × G × G) → ℝ) (_ : is_fm W) }
