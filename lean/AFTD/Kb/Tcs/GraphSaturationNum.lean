import AFTD.Prelude
import AFTD.Kb.Tcs.IsMaximalMatching

/-!
# graph_saturation_num

Topic: graphs   Node: 4e5d77977ef0

Provenance: formalization of a published result. Source: arXiv:2611.37533, Section 1

The saturation number of a simple graph G is the infimum in ℕ∞ of the extended natural cardinalities of the edge sets of all maximal matchings M of G (as subgraphs).
-/

/-- The saturation number of a simple graph G is the infimum of the cardinalities of all maximal matchings in G. -/
noncomputable def graph_saturation_num {V : Type*} (G : SimpleGraph V) : ℕ∞ := ⨅ (M : G.Subgraph) (_ : is_maximal_matching G M), M.edgeSet.encard
