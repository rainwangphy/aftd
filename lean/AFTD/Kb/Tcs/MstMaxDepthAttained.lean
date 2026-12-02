import AFTD.Prelude
import AFTD.Kb.Tcs.MstMaxComparisonDepth
import AFTD.Kb.Tcs.MstOptimalComparisonDepth

/-!
# mst_max_depth_attained

Topic: algorithms   Node: 238e5e3d5ad7

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

For every positive number of edges, a connected finite simple graph with that many labelled edges attains the maximum optimal minimum-spanning-tree comparison depth.
-/

open scoped Classical

private lemma mst_fixed_edge_depths_bounded_1390 (m : ℕ) :
    BddAbove {d : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n))
      (edges : Fin m ≃ G.edgeSet), G.Connected ∧ mst_optimal_comparison_depth G edges = d} := by
  classical
  let P := Σ n : Fin (m+2), Σ G : SimpleGraph (Fin n.val), Fin m ≃ G.edgeSet
  let value : P → ℕ := fun p => mst_optimal_comparison_depth p.2.1 p.2.2
  have hr : (Set.range value).Finite := Set.finite_range value
  apply hr.bddAbove.mono
  rintro d ⟨n,G,edges,connected,rfl⟩
  have h := connected.card_vert_le_card_edgeSet_add_one
  have edgecard : Nat.card G.edgeSet = m := by
    rw [Nat.card_eq_fintype_card]
    simpa using (Fintype.card_congr edges).symm
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, edgecard] at h
  let idx : Fin (m+2) := ⟨n, by omega⟩
  refine ⟨⟨idx,G,edges⟩, ?_⟩
  rfl

private lemma mst_fixed_edge_depths_nonempty_1390 (m : ℕ) :
    {d : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n))
      (edges : Fin m ≃ G.edgeSet), G.Connected ∧ mst_optimal_comparison_depth G edges = d}.Nonempty := by
  classical
  let root : Fin (m+1) := ⟨0, by omega⟩
  let G := SimpleGraph.starGraph root
  have tree : G.IsTree := SimpleGraph.isTree_starGraph root
  have h := tree.card_edgeFinset
  simp only [Fintype.card_fin] at h
  have edgecard : Fintype.card G.edgeSet = m := by
    rw [← SimpleGraph.edgeFinset_card]
    omega
  let edges : Fin m ≃ G.edgeSet := Fintype.equivOfCardEq (by simpa [edgecard])
  exact ⟨_,m+1,G,edges,tree.connected,rfl⟩

theorem mst_max_depth_attained (m : ℕ) (hm : 0 < m) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (edges : Fin m ≃ G.edgeSet),
      G.Connected ∧ mst_optimal_comparison_depth G edges = mst_max_comparison_depth m := by
  have h := Nat.sSup_mem (mst_fixed_edge_depths_nonempty_1390 m) (mst_fixed_edge_depths_bounded_1390 m)
  simpa [mst_max_comparison_depth, Nat.ne_of_gt hm] using h
