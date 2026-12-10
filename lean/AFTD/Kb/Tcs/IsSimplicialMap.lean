import AFTD.Prelude

/-!
# is_simplicial_map

Topic: combinatorics   Node: 7f5dd33160e0

Provenance: formalization of a published result. Source: arXiv:2612.13068, Section 2

For abstract simplicial complexes K of type AbstractSimplicialComplex V and L of type AbstractSimplicialComplex W with decidable equality on W, a vertex map f : V → W is simplicial (is_simplicial_map K L f) if the image of every face of K under f is a face of L.
-/

/-- A map between vertex sets of abstract simplicial complexes is simplicial if it maps every face to a face. -/
def is_simplicial_map {V W : Type*} [DecidableEq W]
    (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W)
    (f : V → W) : Prop := ∀ s ∈ K, s.image f ∈ L
