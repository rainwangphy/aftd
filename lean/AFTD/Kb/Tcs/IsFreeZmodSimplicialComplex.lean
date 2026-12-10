import AFTD.Prelude

/-!
# is_free_zmod_simplicial_complex

Topic: combinatorics   Node: 3644c022995e

Provenance: formalization of a published result. Source: arXiv:2612.13068, Section 2

For an abstract simplicial complex Y of type AbstractSimplicialComplex V equipped with an additive action of ZMod p on V and decidable equality on V, is_free_zmod_simplicial_complex p Y asserts that translation by any g in ZMod p maps faces of Y to faces of Y, and for every nonzero g in ZMod p and every nonempty face s in Y, the image of s under translation by g is not equal to s.
-/

/-- An action of ZMod p on an abstract simplicial complex Y is free if it preserves faces and no non-zero element fixes any nonempty face. -/
def is_free_zmod_simplicial_complex (p : ℕ) {V : Type*} [AddAction (ZMod p) V] [DecidableEq V]
    (Y : AbstractSimplicialComplex V) : Prop := (∀ (g : ZMod p) (s : Finset V), s ∈ Y → s.image (g +ᵥ ·) ∈ Y) ∧
  ∀ (g : ZMod p), g ≠ 0 → ∀ (s : Finset V), s ∈ Y → s.Nonempty → s.image (g +ᵥ ·) ≠ s
