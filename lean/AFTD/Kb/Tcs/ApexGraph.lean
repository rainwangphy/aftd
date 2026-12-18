import AFTD.Prelude

/-!
# apexGraph

Topic: combinatorics   Node: 84f05adc0555

Provenance: helper lemma. step towards op_3926_coherent_2_coloring_vertex_deletions

The apex graph of a graph C on W and a set A ⊆ W is the graph on Option W obtained by adding one new apex vertex (none) adjacent exactly to the vertices of A (and keeping the edges of C).
-/

/-- The graph obtained from C by adjoining one apex vertex adjacent exactly to A. -/
def apexGraph {W : Type*} (C : SimpleGraph W) (A : Set W) : SimpleGraph (Option W) := SimpleGraph.fromEdgeSet
    (Sym2.map (some : W → Option W) '' C.edgeSet ∪
      {e : Sym2 (Option W) | ∃ a ∈ A, e = s(none, some a)})
