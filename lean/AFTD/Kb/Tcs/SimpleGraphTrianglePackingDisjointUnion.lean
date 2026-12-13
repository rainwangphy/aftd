import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteVertexSetEdgeEncodingDisjointIffInterCardLeOne
import AFTD.Kb.Tcs.FiniteVertexSetEdgeEncoding

/-!
# simple_graph_triangle_packing_disjoint_union

Topic: graphs   Node: 1bde825d95b3

Provenance: helper lemma. arXiv:2612.12882, Lemma 2.2

Let G be a finite simple graph and let P and Q be two triangle packings of G with disjoint edge sets. Then their union P ∪ Q is a triangle packing of G of cardinality |P| + |Q|.
-/

/-- The union of two edge-disjoint triangle packings is a triangle packing whose size is the sum of their sizes. -/
theorem simple_graph_triangle_packing_disjoint_union
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P Q : Finset (Finset V))
    (hP_pack : (∀ t ∈ P, G.IsNClique 3 t) ∧
      (P : Set (Finset V)).Pairwise (fun s t => (s ∩ t).card ≤ 1))
    (hQ_pack : (∀ t ∈ Q, G.IsNClique 3 t) ∧
      (Q : Set (Finset V)).Pairwise (fun s t => (s ∩ t).card ≤ 1))
    (h_disj : Disjoint (P.biUnion finite_vertex_set_edge_encoding)
      (Q.biUnion finite_vertex_set_edge_encoding)) :
    (∀ t ∈ P ∪ Q, G.IsNClique 3 t) ∧
    ((P ∪ Q : Set (Finset V)).Pairwise (fun s t => (s ∩ t).card ≤ 1)) ∧
    (P ∪ Q).card = P.card + Q.card := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_union] at ht
    rcases ht with htP | htQ
    · exact hP_pack.1 t htP
    · exact hQ_pack.1 t htQ
  · intro s hs t ht hne
    simp only [Set.mem_union, Finset.mem_coe] at hs ht
    rcases hs with hsP | hsQ
    · rcases ht with htP | htQ
      · exact hP_pack.2 hsP htP hne
      · have hs_sub : finite_vertex_set_edge_encoding s ⊆ P.biUnion finite_vertex_set_edge_encoding :=
          Finset.subset_biUnion_of_mem finite_vertex_set_edge_encoding hsP
        have ht_sub : finite_vertex_set_edge_encoding t ⊆ Q.biUnion finite_vertex_set_edge_encoding :=
          Finset.subset_biUnion_of_mem finite_vertex_set_edge_encoding htQ
        have hd : Disjoint (finite_vertex_set_edge_encoding s) (finite_vertex_set_edge_encoding t) :=
          Disjoint.mono hs_sub ht_sub h_disj
        rwa [← finite_vertex_set_edge_encoding_disjoint_iff_inter_card_le_one]
    · rcases ht with htP | htQ
      · have hs_sub : finite_vertex_set_edge_encoding s ⊆ Q.biUnion finite_vertex_set_edge_encoding :=
          Finset.subset_biUnion_of_mem finite_vertex_set_edge_encoding hsQ
        have ht_sub : finite_vertex_set_edge_encoding t ⊆ P.biUnion finite_vertex_set_edge_encoding :=
          Finset.subset_biUnion_of_mem finite_vertex_set_edge_encoding htP
        have hd : Disjoint (finite_vertex_set_edge_encoding t) (finite_vertex_set_edge_encoding s) :=
          Disjoint.mono ht_sub hs_sub h_disj
        have h1 : (t ∩ s).card ≤ 1 := by
          rwa [← finite_vertex_set_edge_encoding_disjoint_iff_inter_card_le_one]
        rwa [Finset.inter_comm]
      · exact hQ_pack.2 hsQ htQ hne
  · have hdisj_PQ : Disjoint P Q := by
      rw [Finset.disjoint_iff_ne]
      rintro s hs t ht rfl
      have hs_sub : finite_vertex_set_edge_encoding s ⊆ P.biUnion finite_vertex_set_edge_encoding :=
        Finset.subset_biUnion_of_mem finite_vertex_set_edge_encoding hs
      have ht_sub : finite_vertex_set_edge_encoding s ⊆ Q.biUnion finite_vertex_set_edge_encoding :=
        Finset.subset_biUnion_of_mem finite_vertex_set_edge_encoding ht
      have hd : Disjoint (finite_vertex_set_edge_encoding s) (finite_vertex_set_edge_encoding s) :=
        Disjoint.mono hs_sub ht_sub h_disj
      have h_le : (s ∩ s).card ≤ 1 := by
        rwa [finite_vertex_set_edge_encoding_disjoint_iff_inter_card_le_one] at hd
      rw [Finset.inter_self] at h_le
      have h3 : s.card = 3 := (hP_pack.1 s hs).2
      omega
    exact Finset.card_union_of_disjoint hdisj_PQ
