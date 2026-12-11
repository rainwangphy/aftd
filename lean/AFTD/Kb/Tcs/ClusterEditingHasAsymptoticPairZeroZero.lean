import AFTD.Prelude
import AFTD.Kb.Tcs.ClusterEditingHasAsymptoticPair
import AFTD.Kb.Tcs.ClusterEditingDistance
import AFTD.Kb.Tcs.IsClusterGraph
import AFTD.Kb.Tcs.IsClusterGraphIffClusterEditingDistanceEqZero
import AFTD.Kb.Tcs.P3Count

/-!
# cluster_editing_has_asymptotic_pair_zero_zero

Topic: graphs   Node: 8d9f48990977

Provenance: helper lemma. arXiv:2612.12043, Section 5

The pair (0, 0) satisfies `cluster_editing_has_asymptotic_pair 0 0`, so 0 is achievable as both asymptotic cluster editing distance and asymptotic induced P3 density.
-/

/-- Sanity lemma: (0, 0) is an achievable asymptotic pair for cluster editing distance and P3 density. -/
theorem cluster_editing_has_asymptotic_pair_zero_zero : cluster_editing_has_asymptotic_pair 0 0 := by
  refine ⟨fun n => ⊥, ?_⟩
  have hc : ∀ n : ℕ, (↑(cluster_editing_distance (⊥ : SimpleGraph (Fin n))) : ℝ) / (n : ℝ) ^ 2 = 0 := by
    intro n
    have h : cluster_editing_distance (⊥ : SimpleGraph (Fin n)) = 0 := by
      rw [← is_cluster_graph_iff_cluster_editing_distance_eq_zero]
      intro c u hu v hv huv
      have hreach : (⊥ : SimpleGraph (Fin n)).Reachable u v := SimpleGraph.ConnectedComponent.reachable_of_mem_supp c hu hv
      rw [SimpleGraph.reachable_bot] at hreach
      exact False.elim (huv hreach)
    rw [h, Nat.cast_zero, zero_div]
  have hp : ∀ n : ℕ, (↑(p3_count (⊥ : SimpleGraph (Fin n))) : ℝ) / (n : ℝ) ^ 3 = 0 := by
    intro n
    have h : p3_count (⊥ : SimpleGraph (Fin n)) = 0 := by
      unfold p3_count
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro T hT h2
      have hpos : 0 < 2 := by decide
      rw [← h2] at hpos
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      unfold SimpleGraph.edgeFinset Set.toFinset at he
      rw [Finset.mem_map] at he
      obtain ⟨⟨x, hx⟩, -, rfl⟩ := he
      have hbot : (SimpleGraph.induce (T : Set (Fin n)) (⊥ : SimpleGraph (Fin n))) = ⊥ := SimpleGraph.induce_bot (T : Set (Fin n))
      rw [hbot, SimpleGraph.edgeSet_bot] at hx
      exact hx
    rw [h, Nat.cast_zero, zero_div]
  constructor
  · have : (fun (n : ℕ) => (↑(cluster_editing_distance (⊥ : SimpleGraph (Fin n))) : ℝ) / (n : ℝ) ^ 2) = fun _ => 0 := by
      ext n; exact hc n
    rw [this]
    exact tendsto_const_nhds
  · have : (fun (n : ℕ) => (↑(p3_count (⊥ : SimpleGraph (Fin n))) : ℝ) / (n : ℝ) ^ 3) = fun _ => 0 := by
      ext n; exact hp n
    rw [this]
    exact tendsto_const_nhds
