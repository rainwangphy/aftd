import AFTD.Prelude

/-!
# connected_graph_crosses_reachable_cut

Topic: graphs   Node: 83a2372aacca

Provenance: helper lemma. Helper for spanning_trees_symmetric_edge_exchange and OP-2680: a path in the second tree must cross the cut created by deleting an edge of the first.

If two vertices are not reachable in one graph, then every connected graph on the same vertex type has an edge from the first vertex’s reachability class to its complement.
-/

theorem connected_graph_crosses_reachable_cut {V : Type*} (F U : SimpleGraph V)
    (hU : U.Connected) (s t : V) (hne : ¬ F.Reachable s t) :
    ∃ x y, U.Adj x y ∧ F.Reachable s x ∧ ¬ F.Reachable s y := by
  classical
  by_contra! no
  have closed (x y : V) (hxy : U.Adj x y) (hx : F.Reachable s x) : F.Reachable s y := by
    exact no x y hxy hx
  have all (z : V) (hz : U.Reachable s z) : F.Reachable s z := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => exact SimpleGraph.Reachable.rfl
    | tail hxy hyz ih => exact closed _ _ hyz ih
  exact hne (all t (hU s t))
