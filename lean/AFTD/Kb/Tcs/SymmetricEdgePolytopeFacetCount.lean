import AFTD.Prelude
import AFTD.Kb.Tcs.FacetLabelingSetoid
import AFTD.Kb.Tcs.IsFacetLabeling

/-!
# symmetric_edge_polytope_facet_count

Topic: combinatorics   Node: 4efd6f568380

Provenance: formalization of a published result. Source: arXiv:2612.21463, Section 2

The facet number F(G) of the symmetric edge polytope of G is the number of equivalence classes of facet labelings modulo addition of an integer constant.
-/

/-- The number of facets F(G) of the symmetric edge polytope, equal to the number of facet labelings modulo constants. -/
noncomputable def symmetric_edge_polytope_facet_count {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card (Quotient (facet_labeling_setoid G))
