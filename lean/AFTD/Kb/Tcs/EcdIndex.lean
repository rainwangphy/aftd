import AFTD.Prelude
import AFTD.Kb.Tcs.EcdConflictGraph
import AFTD.Kb.Tcs.IsEvenCycleDecomposition

/-!
# ecd_index

Topic: graphs   Node: 9e2da15548cd

Provenance: formalization of a published result. Source: arXiv:2611.41240 Section 1

The even cycle decomposition index of a finite simple graph G is the minimum chromatic number of the conflict graph over all even cycle decompositions of G, taking value infinity if no such decomposition exists.
-/

/-- The even cycle decomposition index of a simple graph G is the minimum chromatic number of the conflict graph over all even cycle decompositions of G, or infinity if no ecd exists. -/
noncomputable def ecd_index {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ∞ := ⨅ (𝒟 : Set G.Subgraph) (_ : is_even_cycle_decomposition G 𝒟), (ecd_conflict_graph G 𝒟).chromaticNumber
