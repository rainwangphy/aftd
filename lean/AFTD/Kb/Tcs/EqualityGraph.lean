import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonDecisionTree
import AFTD.Kb.Tcs.EqualityEdges

/-!
# equalityGraph

Topic: algorithms   Node: 29e7679a082b

Provenance: formalization of a published result. Source: arXiv:2612.09448, Section 2

The simple graph on Fin n formed by the set of queried pairs whose comparison returned equality along the execution of comparison decision tree T on coloring chi.
-/

/-- The graph of queried pairs whose comparison returned equality in the execution of T on chi. -/
def equalityGraph {n : ℕ} {β : Type} {C : Type*} [DecidableEq C] (T : ComparisonDecisionTree n β) (χ : Fin n → C) : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (equalityEdges T χ : Set (Sym2 (Fin n)))
