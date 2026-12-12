import AFTD.Prelude
import AFTD.Kb.Tcs.TreeHittingTimeIndex
import AFTD.Kb.Tcs.TreeHittingTimeIndexOfIso

/-!
# tree_hitting_time_index_two_verts

Topic: graphs   Node: f01019f64cdd

Provenance: helper lemma. arXiv:2611.34295 Sec. 3

For any finite vertex type V with exactly 2 vertices and any simple graph T on V that is a tree, the hitting time index of T is equal to the hitting time index of SimpleGraph.pathGraph 2.
-/

private lemma tree_hitting_time_index_two_verts_adj {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (hn : Fintype.card V = 2) {u v : V} (huv : u ≠ v) : T.Adj u v := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u v
  have hlt : p.length < 2 := by
    simpa [hn] using hp.length_lt
  have hpos : 0 < p.length := by
    rw [← SimpleGraph.Walk.not_nil_iff_lt_length]
    exact SimpleGraph.Walk.not_nil_of_ne huv
  have hlen : p.length = 1 := by omega
  exact SimpleGraph.Walk.exists_length_eq_one_iff.mp ⟨p, hlen⟩

/-- Every tree on two vertices has hitting time index equal to that of the path graph P_2. -/
theorem tree_hitting_time_index_two_verts {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (hn : Fintype.card V = 2) : tree_hitting_time_index T = tree_hitting_time_index (SimpleGraph.pathGraph 2) := by
  let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hn
  have iso : T ≃g SimpleGraph.pathGraph 2 :=
    RelIso.mk e (by
      rw [SimpleGraph.pathGraph_two_eq_top]
      simp only [SimpleGraph.top_adj, ne_eq]
      intro a b
      constructor
      · intro h
        exact tree_hitting_time_index_two_verts_adj T hT hn (fun heq => h (by rw [heq]))
      · intro h
        exact fun heq => h.ne (e.injective heq))
  exact tree_hitting_time_index_of_iso T 2 iso
