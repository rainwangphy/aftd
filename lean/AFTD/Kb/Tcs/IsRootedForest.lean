import AFTD.Prelude

/-!
# IsRootedForest

Topic: combinatorics   Node: 481c36e30f37

Provenance: helper lemma. step towards op_3926_coherent_2_coloring_vertex_deletions

A pair (F, S) consisting of an edge set F and a root set S on a vertex type W is a rooted forest if F is acyclic and every vertex reaches exactly one root in S through edges of F.
-/

/-- Rooted forest: an acyclic edge set in which every vertex has a unique reachable root in S. -/
def IsRootedForest {W : Type*} (F : Set (Sym2 W)) (S : Set W) : Prop := (SimpleGraph.fromEdgeSet F).IsAcyclic ∧
    ∀ u : W, ∃! r : W, r ∈ S ∧ (SimpleGraph.fromEdgeSet F).Reachable u r
