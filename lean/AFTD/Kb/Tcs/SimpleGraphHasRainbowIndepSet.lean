import AFTD.Prelude

/-!
# simple_graph_has_rainbow_indep_set

Topic: graphs   Node: afe0e5585c0b

Provenance: formalization of a published result. Source: arXiv:2612.38967: Sec. 1

For an indexed family I of subsets of vertices in a graph G, a rainbow independent set of size m consists of a finite independent set S of size m in G (satisfying G.IsNIndepSet m S) and an injective map c from S to ι such that each vertex v in S belongs to I (c v).
-/

/-- Predicate that an indexed family of vertex subsets in a simple graph has a rainbow independent set of size m. -/
def simple_graph_has_rainbow_indep_set {V ι : Type*} (G : SimpleGraph V) (I : ι → Set V) (m : ℕ) : Prop := ∃ S : Finset V, G.IsNIndepSet m S ∧ ∃ c : S → ι, Function.Injective c ∧ ∀ v : S, (v : V) ∈ I (c v)
