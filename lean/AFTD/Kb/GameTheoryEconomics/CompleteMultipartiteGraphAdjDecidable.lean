import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CompleteMultipartiteGraph

/-!
# completeMultipartiteGraphAdjDecidable

Topic: combinatorial_games   Node: 9491c74b5253

Provenance: formalization of a published result. Source: arXiv:2612.25267 Section 1

Adjacency in a complete multipartite graph is decidable whenever equality on the index set of parts is decidable.
-/

/-- Decidability of adjacency in a complete multipartite graph with decidable part equality. -/
instance completeMultipartiteGraphAdjDecidable {I : Type*} [DecidableEq I] (V : I → Type*) : DecidableRel (completeMultipartiteGraph V).Adj := fun x y => inferInstanceAs (Decidable (x.1 ≠ y.1))
