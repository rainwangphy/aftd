import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# IsHolyGraph

Topic: combinatorics   Node: a2e170b77366

Provenance: formalization of a published result. Source: arXiv:2612.12109 Section 1

An ordered graph is holy if: (H1) for any i < j < k, an edge (i,k) implies (i,j) or (j,k) is an edge; (H2) for any i < j < k, not both (i,j) and (j,k) are edges; (H3) for any i < j < k < l, an edge (i,l) implies (j,k) is not an edge.
-/

/-- A simple graph on a linearly ordered vertex set is holy if it satisfies (H1), (H2), and (H3). -/
def IsHolyGraph {V : Type*} [LinearOrder V] (G : SimpleGraph V) : Prop :=
  (∀ i j k : V, i < j → j < k → G.Adj i k → G.Adj i j ∨ G.Adj j k) ∧
  (∀ i j k : V, i < j → j < k → ¬(G.Adj i j ∧ G.Adj j k)) ∧
  (∀ i j k l : V, i < j → j < k → k < l → G.Adj i l → ¬G.Adj j k)
