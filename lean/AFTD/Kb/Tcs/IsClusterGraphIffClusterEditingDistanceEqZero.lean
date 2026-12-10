import AFTD.Prelude
import AFTD.Kb.Tcs.ExistsOptimalClusterEditingSetoid
import AFTD.Kb.Tcs.ClusterEditingDistance
import AFTD.Kb.Tcs.IsClusterGraph
import AFTD.Kb.Tcs.ClusterEditingCost
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# is_cluster_graph_iff_cluster_editing_distance_eq_zero

Topic: graphs   Node: 5db93368a62b

Provenance: formalization of a published result. Source: arXiv:2612.12043 Section 1 and Section 3

A finite simple graph G is a cluster graph if and only if its cluster editing distance tau(G) is zero.
-/

private lemma is_cluster_graph_iff_cluster_editing_distance_eq_zero_from_rel_setoid_reachable_rel
    {V : Type*} (P : Setoid V) {u v : V}
    (h : (SimpleGraph.fromRel ⇑P).Reachable u v) : P.r u v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact P.refl _
  | cons hadj p ih =>
      refine P.trans ?_ ih
      have h' := (SimpleGraph.fromRel_adj ⇑P _ _).mp hadj
      rcases h'.2 with hr | hr
      · exact hr
      · exact P.symm hr

/-- A finite simple graph is a cluster graph if and only if its cluster editing distance is zero. -/
theorem is_cluster_graph_iff_cluster_editing_distance_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    is_cluster_graph G ↔ cluster_editing_distance G = 0 := by
  classical
  constructor
  · intro hcluster
    apply Nat.sInf_eq_zero.mpr
    left
    refine ⟨G.reachableSetoid, ?_⟩
    show (symmDiff G.edgeFinset (SimpleGraph.fromRel ⇑G.reachableSetoid).edgeFinset).card = 0
    rw [Finset.card_eq_zero, Finset.symmDiff_eq_empty, SimpleGraph.edgeFinset_inj]
    ext a b
    rw [SimpleGraph.fromRel_adj]
    constructor
    · intro hab
      exact ⟨hab.ne, Or.inl hab.reachable⟩
    · rintro ⟨hne, hreach | hreach⟩
      · have hb : b ∈ (G.connectedComponentMk a).supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          exact (SimpleGraph.ConnectedComponent.sound hreach).symm
        exact hcluster (G.connectedComponentMk a)
          SimpleGraph.ConnectedComponent.connectedComponentMk_mem hb hne
      · have ha : a ∈ (G.connectedComponentMk b).supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          exact (SimpleGraph.ConnectedComponent.sound hreach).symm
        exact (hcluster (G.connectedComponentMk b)
          SimpleGraph.ConnectedComponent.connectedComponentMk_mem ha (Ne.symm hne)).symm
  · intro hzero
    obtain ⟨P, hP⟩ := exists_optimal_cluster_editing_setoid G
    have hcost : cluster_editing_cost G P = 0 := by rw [hP, hzero]
    unfold cluster_editing_cost at hcost
    rw [Finset.card_eq_zero, Finset.symmDiff_eq_empty, SimpleGraph.edgeFinset_inj] at hcost
    subst hcost
    intro c u hu v hv huv
    show (SimpleGraph.fromRel ⇑P).Adj u v
    rw [SimpleGraph.fromRel_adj]
    refine ⟨huv, Or.inl ?_⟩
    exact is_cluster_graph_iff_cluster_editing_distance_eq_zero_from_rel_setoid_reachable_rel P
      (SimpleGraph.ConnectedComponent.reachable_of_mem_supp c hu hv)
