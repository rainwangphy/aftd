import AFTD.Prelude

/-!
# completeMultipartiteGraph

Topic: combinatorial_games   Node: e3f039f064b6

Provenance: formalization of a published result. Source: arXiv:2612.25267 Section 1

The complete multipartite graph with parts indexed by I and vertex types V i has vertex set the disjoint union of the V i, and two vertices are adjacent if and only if they belong to different parts.
-/

/-- The complete multipartite graph with parts indexed by I and part types V i, where two vertices are adjacent if and only if they lie in different parts. -/
def completeMultipartiteGraph {I : Type*} (V : I → Type*) : SimpleGraph (Σ i : I, V i) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩
