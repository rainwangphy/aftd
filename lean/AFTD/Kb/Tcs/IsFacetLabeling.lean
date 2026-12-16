import AFTD.Prelude
import AFTD.Kb.Tcs.IsLipschitzLabeling
import AFTD.Kb.Tcs.TightEdgeGraph

/-!
# is_facet_labeling

Topic: combinatorics   Node: 8556d2c971dc

Provenance: formalization of a published result. Source: arXiv:2612.21463, Section 2

An integer labeling f of a graph G is a facet labeling if it is 1-Lipschitz and its tight-edge graph is connected.
-/

/-- A labeling is a facet labeling if it is 1-Lipschitz and its tight-edge graph is connected. -/
def is_facet_labeling {V : Type*} (G : SimpleGraph V) (f : V → ℤ) : Prop :=
  is_lipschitz_labeling G f ∧ (tight_edge_graph G f).Connected
