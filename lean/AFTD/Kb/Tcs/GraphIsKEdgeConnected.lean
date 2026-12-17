import AFTD.Prelude
import AFTD.Kb.Tcs.GraphCut

/-!
# graph_is_k_edge_connected

Topic: graphs   Node: 7821f9db5c38

Provenance: formalization of a published result. Source: arXiv:2612.24859 Sec. 1

A finite simple graph G is k-edge-connected if it has at least 2 vertices and every non-empty proper vertex subset S has edge cut size at least k.
-/

/-- A finite simple graph is k-edge-connected if it has at least two vertices and every nonempty proper vertex cut has size at least k. -/
def graph_is_k_edge_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  2 ≤ Fintype.card V ∧
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → k ≤ graph_cut G S
