import AFTD.Prelude

/-!
# graph_partitionable_into_two_spanning_trees

Topic: combinatorics   Node: 6a2e697b195b

Provenance: formalization of a published result. Source: scout/2612-26857-coherent-colorings-of-matroids.md:1028

A graph G can be partitioned into two spanning trees if its edge set can be partitioned into two disjoint subsets each of which forms a spanning tree of G.
-/

/-- A graph can be partitioned into two spanning trees if its edge set partitions into two spanning trees. -/
def graph_partitionable_into_two_spanning_trees {V : Type*} (G : SimpleGraph V) : Prop := ∃ T₁ T₂ : Set (Sym2 V),
    T₁ ∪ T₂ = G.edgeSet ∧ Disjoint T₁ T₂ ∧
    (SimpleGraph.fromEdgeSet T₁).IsTree ∧
    (SimpleGraph.fromEdgeSet T₂).IsTree
