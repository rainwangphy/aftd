import AFTD.Prelude

/-!
# quarticTourIndicator

Topic: graphs   Node: 924a5d7a268f

Provenance: formalization of a published result. Source: knowledgebase

For a type I and simple graphs G and A on the vertex set I, quarticTourIndicator G A is the indicator function from G.edgeSet to the integers ℤ mapping each edge e of G (with e.val : Sym2 I) to the integer 1 if e.val ∈ A.edgeSet, and to the integer 0 otherwise.
-/

open scoped Classical in
/-- The indicator function from the edge set of G to ℤ for a subgraph A. -/
noncomputable def quarticTourIndicator {I : Type*} (G A : SimpleGraph I) : G.edgeSet → ℤ := fun e => if e.val ∈ A.edgeSet then 1 else 0
