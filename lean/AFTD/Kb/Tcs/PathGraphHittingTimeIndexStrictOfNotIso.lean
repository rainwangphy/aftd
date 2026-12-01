import AFTD.Prelude
import AFTD.Kb.Tcs.TreeHittingTimeIndex
import AFTD.Kb.Tcs.FiniteNonpathTreeHasEligiblePendantArms
import AFTD.Kb.Tcs.TreeAttachPendantPathIsTree
import AFTD.Kb.Tcs.TreeHittingTimeIndexPendantArmSplice
import AFTD.Kb.Tcs.GraphHittingTimeIndexIso
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# path_graph_hitting_time_index_strict_of_not_iso

Topic: graphs   Node: 6c15ff0ad1bf

Provenance: helper lemma. step towards path_graph_maximality_hitting_time_index

For any finite vertex type V with at least 2 vertices and any simple graph T on V that is a tree, if T is not isomorphic to SimpleGraph.pathGraph (Fintype.card V), then the hitting time index of T is strictly less than the hitting time index of SimpleGraph.pathGraph (Fintype.card V).
-/

/-- Any tree on at least 2 vertices that is not isomorphic to the path graph has strictly smaller hitting time index than the path graph. -/
theorem path_graph_hitting_time_index_strict_of_not_iso {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (hnot : ¬ Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V))) : tree_hitting_time_index T < tree_hitting_time_index (SimpleGraph.pathGraph (Fintype.card V)) := by
  classical
  have improve (H : SimpleGraph V) (hH : H.IsTree)
      (h : ¬ Nonempty (H ≃g SimpleGraph.pathGraph (Fintype.card V))) :
      ∃ J : SimpleGraph V, J.IsTree ∧ tree_hitting_time_index H < tree_hitting_time_index J := by
    obtain ⟨a,b,p,G,r,ha,hab,hp,hg,⟨e⟩⟩ := finite_nonpath_tree_has_eligible_pendant_arms H hH hn h
    let N := tree_attach_pendant_path (a+b) G r
    let f : V ≃ Fin (a+b) ⊕ Fin p := (e.toEquiv.trans (Equiv.sumAssoc _ _ _).symm).trans
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))
    let j := SimpleGraph.Iso.comap f N
    refine ⟨N.comap f,j.isTree_iff.mpr (tree_attach_pendant_path_is_tree _ G hg r),?_⟩
    rw [graph_hitting_time_index_iso e,graph_hitting_time_index_iso j]
    exact tree_hitting_time_index_pendant_arm_splice a b p ha hab hp G hg.connected r
  letI : Fintype (SimpleGraph V) := Fintype.ofFinite _
  let trees : Finset (SimpleGraph V) := Finset.univ.filter (fun H => H.IsTree)
  have mem (H : SimpleGraph V) : H∈trees ↔ H.IsTree := by simp [trees]
  obtain ⟨M,hM,hmax⟩ := trees.exists_max_image tree_hitting_time_index ⟨T,(mem T).mpr hT⟩
  have iso : Nonempty (M ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
    by_contra e
    obtain ⟨J,hJ,lt⟩ := improve M ((mem M).mp hM) e
    exact lt.not_ge (hmax J ((mem J).mpr hJ))
  obtain ⟨J,hJ,lt⟩ := improve T hT hnot
  rw [← graph_hitting_time_index_iso iso.some]
  exact lt_of_lt_of_le lt (hmax J ((mem J).mpr hJ))
