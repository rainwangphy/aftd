import AFTD.Prelude

/-!
# isCut

Topic: combinatorics   Node: cf431a4731e6

Provenance: formalization of a published result. Source: scout/2612-21463-extremal-facet-counts-for-symmetric-edge-polytopes.md:367

A set of edges C is a cut of G if there exists a vertex subset A such that C is the cut determined by A.
-/

/-- Predicate asserting that a set of edges is a cut of G. -/
def isCut {V : Type*} (G : SimpleGraph V) (C : Set (Sym2 V)) : Prop := ∃ A : Set V, C = (G.between A Aᶜ).edgeSet
