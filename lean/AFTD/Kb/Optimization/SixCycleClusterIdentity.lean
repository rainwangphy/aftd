import AFTD.Prelude
import AFTD.Kb.Optimization.ClusterGraphIncidenceMatrix
import AFTD.Kb.Optimization.IndicatorTypeEven
import AFTD.Kb.Optimization.IndicatorTypesConsecutive
import AFTD.Kb.Optimization.ClusterNodes

/-!
# six_cycle_cluster_identity

Topic: integer_programming   Node: 9f43093c4a40

Provenance: formalization of a published result. Source: arXiv:2611.33631, Lemma 7, equation (3.2)

For every t ∈ Fin 3 and edge e ∈ Fin 24, the indicator vector indicator_types_consecutive t evaluated at e equals indicator_type_even ⟨(t.val + 1) % 3, by omega⟩ e + ∑ v ∈ cluster_nodes ⟨(2 * t.val + 4) % 6, by omega⟩, cluster_graph_incidence_matrix e v and also equals indicator_type_even ⟨(t.val + 2) % 3, by omega⟩ e + ∑ v ∈ cluster_nodes ⟨(2 * t.val + 3) % 6, by omega⟩, cluster_graph_incidence_matrix e v.
-/

lemma six_cycle_cluster_identity_sum_cluster_nodes (f : Fin 12 → ℝ) (j : Fin 6) :
    ∑ v ∈ cluster_nodes j, f v = f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩ := by
  unfold cluster_nodes
  have hne : (⟨2 * j.val, by omega⟩ : Fin 12) ≠ ⟨2 * j.val + 1, by omega⟩ := by
    intro h
    have := Fin.mk.inj h
    omega
  rw [Finset.sum_pair hne]

/-- Identity (3.2): each column generator X_t has two representations via A_{t+1} and A_{t+2}. -/
lemma six_cycle_cluster_identity (t : Fin 3) (e : Fin 24) :
    let s1 : Fin 3 := ⟨(t.val + 1) % 3, by omega⟩
    let s2 : Fin 3 := ⟨(t.val + 2) % 3, by omega⟩
    let c1 : Fin 6 := ⟨(2 * t.val + 4) % 6, by omega⟩
    let c2 : Fin 6 := ⟨(2 * t.val + 3) % 6, by omega⟩
    indicator_types_consecutive t e = indicator_type_even s1 e + ∑ v ∈ cluster_nodes c1, cluster_graph_incidence_matrix e v ∧
    indicator_types_consecutive t e = indicator_type_even s2 e + ∑ v ∈ cluster_nodes c2, cluster_graph_incidence_matrix e v := by
  dsimp
  rw [six_cycle_cluster_identity_sum_cluster_nodes, six_cycle_cluster_identity_sum_cluster_nodes]
  unfold indicator_types_consecutive indicator_type_even cluster_graph_incidence_matrix
  dsimp
  fin_cases t <;> fin_cases e <;> norm_num
