import AFTD.Prelude

/-!
# isMaximalCut

Topic: combinatorics   Node: bfdac77f35f8

Provenance: formalization of a published result. Source: scout/2612-21463-extremal-facet-counts-for-symmetric-edge-polytopes.md:376

A cut C is inclusion-maximal if it is a cut of G and not strictly contained in any other cut of G.
-/

/-- Predicate asserting that a cut is inclusion-maximal among all cuts of G. -/
def isMaximalCut {V : Type*} (G : SimpleGraph V) (C : Set (Sym2 V)) : Prop := Maximal (fun E ↦ ∃ A : Set V, E = (G.between A Aᶜ).edgeSet) C
