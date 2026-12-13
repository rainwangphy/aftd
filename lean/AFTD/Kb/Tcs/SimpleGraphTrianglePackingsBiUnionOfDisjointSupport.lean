import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteVertexSetEdgeEncodingDisjointIffInterCardLeOne
import AFTD.Kb.Tcs.FiniteVertexSetEdgeEncoding

/-!
# simple_graph_triangle_packings_biUnion_of_disjoint_support

Topic: graphs   Node: b6ba4c9ef78a

Provenance: helper lemma. arXiv:2612.12882, Lemma 2.2

Let G be a finite simple graph, (D_i) a finite pairwise disjoint family of edge sets, and for each i, let T_i be a triangle packing of G whose edges are contained in D_i. Then the union of all T_i across i is a triangle packing of G whose cardinality is the sum of the cardinalities of T_i.
-/

/-- The union of triangle packings with pairwise disjoint edge domains is a triangle packing with sum cardinality. -/
theorem simple_graph_triangle_packings_biUnion_of_disjoint_support
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → Finset (Sym2 V))
    (T : ι → Finset (Finset V))
    (hD_disj : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hT_pack : ∀ i, (∀ t ∈ T i, G.IsNClique 3 t) ∧
      (T i : Set (Finset V)).Pairwise (fun s t => (s ∩ t).card ≤ 1))
    (hT_supp : ∀ i, (T i).biUnion finite_vertex_set_edge_encoding ⊆ D i) :
    (∀ t ∈ Finset.univ.biUnion T, G.IsNClique 3 t) ∧
    ((Finset.univ.biUnion T : Set (Finset V)).Pairwise (fun s t => (s ∩ t).card ≤ 1)) ∧
    (Finset.univ.biUnion T).card = ∑ i, (T i).card := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨i, hi⟩
    exact (hT_pack i).1 t hi
  · intro s hs t ht hne
    rw [Finset.mem_coe, Finset.mem_biUnion] at hs ht
    rcases hs with ⟨i, -, hi⟩
    rcases ht with ⟨j, -, hj⟩
    by_cases hij : i = j
    · subst hij
      exact (hT_pack i).2 hi hj hne
    · have hs_sub : finite_vertex_set_edge_encoding s ⊆ D i := by
        calc finite_vertex_set_edge_encoding s
          _ ⊆ (T i).biUnion finite_vertex_set_edge_encoding :=
            Finset.subset_biUnion_of_mem finite_vertex_set_edge_encoding hi
          _ ⊆ D i := hT_supp i
      have ht_sub : finite_vertex_set_edge_encoding t ⊆ D j := by
        calc finite_vertex_set_edge_encoding t
          _ ⊆ (T j).biUnion finite_vertex_set_edge_encoding :=
            Finset.subset_biUnion_of_mem finite_vertex_set_edge_encoding hj
          _ ⊆ D j := hT_supp j
      have hd : Disjoint (finite_vertex_set_edge_encoding s) (finite_vertex_set_edge_encoding t) :=
        Disjoint.mono hs_sub ht_sub (hD_disj hij)
      rwa [← finite_vertex_set_edge_encoding_disjoint_iff_inter_card_le_one]
  · have h_disj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint T := by
      intro i _ j _ hij
      change Disjoint (T i) (T j)
      rw [Finset.disjoint_iff_ne]
      rintro s hs t ht rfl
      have hs_sub : finite_vertex_set_edge_encoding s ⊆ D i := by
        calc finite_vertex_set_edge_encoding s
          _ ⊆ (T i).biUnion finite_vertex_set_edge_encoding :=
            Finset.subset_biUnion_of_mem finite_vertex_set_edge_encoding hs
          _ ⊆ D i := hT_supp i
      have ht_sub : finite_vertex_set_edge_encoding s ⊆ D j := by
        calc finite_vertex_set_edge_encoding s
          _ ⊆ (T j).biUnion finite_vertex_set_edge_encoding :=
            Finset.subset_biUnion_of_mem finite_vertex_set_edge_encoding ht
          _ ⊆ D j := hT_supp j
      have hd : Disjoint (finite_vertex_set_edge_encoding s) (finite_vertex_set_edge_encoding s) :=
        Disjoint.mono hs_sub ht_sub (hD_disj hij)
      have h_le : (s ∩ s).card ≤ 1 := by
        rwa [finite_vertex_set_edge_encoding_disjoint_iff_inter_card_le_one] at hd
      rw [Finset.inter_self] at h_le
      have h3 : s.card = 3 := (hT_pack i).1 s hs |>.card_eq
      omega
    exact Finset.card_biUnion h_disj
