import AFTD.Prelude
import AFTD.Kb.Tcs.DegreeMonotonePathOrderLe

/-!
# is_degree_monotone_path_q_saturated

Topic: graphs   Node: 3f5dcc5b4134

Provenance: formalization of a published result. Source: arXiv:2612.23384, Section 1

A simple graph G on a finite vertex set is q-saturated for degree-monotone paths if every degree-monotone path in G has at most q vertices, and for every non-edge e of G, adding e creates a degree-monotone path of order at least q + 1.
-/

open scoped Classical in
/-- A simple graph G is q-saturated for degree-monotone paths if every degree-monotone path in G has at most q vertices, but adding any non-edge creates a degree-monotone path of order at least q + 1. -/
def is_degree_monotone_path_q_saturated {V : Type*} [Fintype V]
    (G : SimpleGraph V) (q : ℕ) : Prop :=
  degree_monotone_path_order_le G q ∧
  ∀ e ∈ Gᶜ.edgeSet, ¬ degree_monotone_path_order_le (G ⊔ SimpleGraph.fromEdgeSet {e}) q
