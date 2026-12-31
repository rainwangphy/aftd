import AFTD.Prelude
import AFTD.Kb.Tcs.HypercubeGraphDegree
import AFTD.Kb.Tcs.HypercubeGraph
import AFTD.Kb.GameTheoryEconomics.LinkstonesHypercubeThreeSecondPlayerWin
import AFTD.Kb.Tcs.Order
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# hypercube_induced_edges_add_cut_edges

Topic: graphs   Node: 8bcc1f10ac83

Provenance: helper lemma. arXiv:2612.44476, proof of Lemma 2.2

For any natural number q and any vertex subset A in the hypercube graph hypercube_graph q, twice the number of edges induced by A plus the number of edges crossing between A and its complement equals |A| * q.
-/

lemma hypercube_induced_edges_add_cut_edges_induced_neighborFinset (q : ℕ) (A : Finset (Fin q → Bool)) (v : ↑(A : Set (Fin q → Bool))) :
    ((hypercube_graph q).induce (A : Set (Fin q → Bool))).degree v =
    ((hypercube_graph q).neighborFinset v.val ∩ A).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap : (((hypercube_graph q).induce (A : Set (Fin q → Bool))).neighborFinset v).map
      ⟨Subtype.val, Subtype.val_injective⟩ = (hypercube_graph q).neighborFinset v.val ∩ A := by
    ext w
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset, Finset.mem_inter]
    constructor
    · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩
      exact ⟨hadj, hw'⟩
    · rintro ⟨hadj, hw⟩
      exact ⟨⟨w, hw⟩, hadj, rfl⟩
  rw [← hmap, Finset.card_map]

lemma hypercube_induced_edges_add_cut_edges_between_neighborFinset (q : ℕ) (A : Finset (Fin q → Bool)) (v : Fin q → Bool) (hv : v ∈ A) :
    ((hypercube_graph q).between (A : Set (Fin q → Bool)) (A : Set (Fin q → Bool))ᶜ).degree v =
    ((hypercube_graph q).neighborFinset v ∩ Aᶜ).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.between_adj, Finset.mem_inter, Set.mem_compl_iff]
  constructor
  · rintro ⟨hadj, (⟨-, hw'⟩ | ⟨hw', -⟩)⟩
    · rw [Finset.mem_compl]
      exact ⟨hadj, hw'⟩
    · exact False.elim (hw' hv)
  · rintro ⟨hadj, hw⟩
    rw [Finset.mem_compl] at hw
    exact ⟨hadj, Or.inl ⟨hv, hw⟩⟩

/-- Twice the number of induced edges plus the number of cut edges of any vertex subset A in the hypercube Q_q equals |A| * q. -/
theorem hypercube_induced_edges_add_cut_edges (q : ℕ) (A : Finset (Fin q → Bool)) :
    2 * ((hypercube_graph q).induce (A : Set (Fin q → Bool))).edgeFinset.card +
      ((hypercube_graph q).between (A : Set (Fin q → Bool)) (A : Set (Fin q → Bool))ᶜ).edgeFinset.card =
    A.card * q := by
  have h_deg (v : Fin q → Bool) :
      (hypercube_graph q).degree v =
      ((hypercube_graph q).neighborFinset v ∩ A).card + ((hypercube_graph q).neighborFinset v ∩ Aᶜ).card := by
    have hdisj : Disjoint ((hypercube_graph q).neighborFinset v ∩ A) ((hypercube_graph q).neighborFinset v ∩ Aᶜ) :=
      disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left, Finset.union_compl,
      Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
  have h1 : ∑ v ∈ A, ((hypercube_graph q).neighborFinset v ∩ A).card =
      2 * ((hypercube_graph q).induce (A : Set (Fin q → Bool))).edgeFinset.card := by
    rw [← Finset.sum_coe_sort]
    have h_ind : (∑ v : ↑(A : Set (Fin q → Bool)), ((hypercube_graph q).induce (A : Set (Fin q → Bool))).degree v) =
        2 * ((hypercube_graph q).induce (A : Set (Fin q → Bool))).edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges ((hypercube_graph q).induce (A : Set (Fin q → Bool)))
    rw [← h_ind]
    apply Finset.sum_congr rfl
    intro v _
    rw [hypercube_induced_edges_add_cut_edges_induced_neighborFinset]
  have h2 : ∑ v ∈ A, ((hypercube_graph q).neighborFinset v ∩ Aᶜ).card =
      ((hypercube_graph q).between (A : Set (Fin q → Bool)) (A : Set (Fin q → Bool))ᶜ).edgeFinset.card := by
    have hbip : ((hypercube_graph q).between (A : Set (Fin q → Bool)) (A : Set (Fin q → Bool))ᶜ).IsBipartiteWith (↑A) (↑(Aᶜ)) := by
      rw [Finset.coe_compl]
      exact SimpleGraph.between_isBipartiteWith (G := hypercube_graph q) disjoint_compl_right
    have h_card := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip
    rw [← h_card]
    apply Finset.sum_congr rfl
    intro v hv
    rw [hypercube_induced_edges_add_cut_edges_between_neighborFinset q A v hv]
  have h_sum : ∑ v ∈ A, (hypercube_graph q).degree v =
      ∑ v ∈ A, (((hypercube_graph q).neighborFinset v ∩ A).card + ((hypercube_graph q).neighborFinset v ∩ Aᶜ).card) := by
    apply Finset.sum_congr rfl
    intro v _
    exact h_deg v
  rw [Finset.sum_add_distrib, h1, h2] at h_sum
  have h_total : ∑ v ∈ A, (hypercube_graph q).degree v = A.card * q := by
    simp [hypercube_graph_degree]
  linarith
