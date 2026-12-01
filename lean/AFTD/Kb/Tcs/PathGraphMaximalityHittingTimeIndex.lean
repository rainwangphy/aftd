import AFTD.Prelude
import AFTD.Kb.Tcs.TreeHittingTimeIndex
import AFTD.Kb.Tcs.TreeHittingTimeIndexOfIso
import AFTD.Kb.Tcs.PathGraphHittingTimeIndexStrictOfNotIso
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# path_graph_maximality_hitting_time_index

Topic: graphs   Node: 3fb67dbd6477

Provenance: formalization of a published result. Source: The tree question is posed in arXiv:2611.34295, Section 3. Theorem 3 of https://doi.org/10.5281/zenodo.24574394 gives the full maximum and uniqueness criterion. Independent proof here by a farthest branching vertex and a strict splice for every eligible core.

For any finite vertex type V with at least 2 vertices and any simple graph T on V that is a tree, the hitting time index of T is at most the hitting time index of the path graph on Fintype.card V vertices, and equality holds if and only if T is isomorphic to SimpleGraph.pathGraph (Fintype.card V).
-/

/-- Conjecture: the path graph P_n maximizes the hitting time index among all trees on n vertices, with unique equality up to isomorphism. -/
theorem path_graph_maximality_hitting_time_index {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) : tree_hitting_time_index T ≤ tree_hitting_time_index (SimpleGraph.pathGraph (Fintype.card V)) ∧ (tree_hitting_time_index T = tree_hitting_time_index (SimpleGraph.pathGraph (Fintype.card V)) ↔ Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V))) := by
  by_cases h : Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V))
  · have eq := tree_hitting_time_index_of_iso T _ h.some
    exact ⟨eq.le,⟨fun _ => h,fun _ => eq⟩⟩
  · have lt := path_graph_hitting_time_index_strict_of_not_iso T hT hn h
    exact ⟨lt.le,⟨fun eq => (lt.ne eq).elim,fun iso => (h iso).elim⟩⟩
