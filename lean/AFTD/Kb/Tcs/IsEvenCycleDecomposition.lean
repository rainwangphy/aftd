import AFTD.Prelude
import AFTD.Kb.Tcs.IsEvenCycle

/-!
# is_even_cycle_decomposition

Topic: graphs   Node: f03bc09da1cf

Provenance: formalization of a published result. Source: arXiv:2611.41240 Section 1

A set D of subgraphs of a finite simple graph G is an even cycle decomposition if every subgraph in D is an even cycle in G and their edge sets partition the edge set of G.
-/

/-- An even cycle decomposition of G is a set of subgraphs of G that are even cycles and whose edge sets partition E(G). -/
def is_even_cycle_decomposition {V : Type*} [Fintype V] (G : SimpleGraph V) (𝒟 : Set G.Subgraph) : Prop := (∀ C ∈ 𝒟, is_even_cycle G C) ∧ (∀ e ∈ G.edgeSet, ∃! C ∈ 𝒟, e ∈ C.edgeSet)
