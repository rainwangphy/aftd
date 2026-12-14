import AFTD.Prelude
import AFTD.Kb.Tcs.ColorAvoidingSubgraph

/-!
# weakened_graph_ramsey_number

Topic: graphs   Node: a829ace1cad9

Provenance: formalization of a published result. Source: arXiv:2612.18292 Section 1

The (t-1)-chromatic t-colour Ramsey number of a simple graph H is the least integer n such that every t-edge-colouring of the complete graph K_n contains an isomorphic copy of H avoiding at least one colour.
-/

/-- The (t-1)-chromatic t-colour Ramsey number of a simple graph H. -/
noncomputable def weakened_graph_ramsey_number {V : Type*} (H : SimpleGraph V) (t : ℕ) : ℕ := sInf {n : ℕ | ∀ c : (SimpleGraph.completeGraph (Fin n)).edgeSet → Fin t,
    ∃ j : Fin t, H.IsContained (color_avoiding_subgraph (SimpleGraph.completeGraph (Fin n)) c j)}
