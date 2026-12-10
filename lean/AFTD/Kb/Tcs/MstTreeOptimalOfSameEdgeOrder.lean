import AFTD.Prelude
import AFTD.Kb.Tcs.MstWeight
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# mst_tree_optimal_of_same_edge_order

Topic: algorithms   Node: fdeb8705f266

Provenance: helper lemma. Helper for OP-2680, https://arxiv.org/abs/2611.40522. It is the hypothesis of mst_solver_if_edge_order_invariant; with it, mst_max_comparison_depth_superadditive follows from mst_max_depth_superadditive_if_solvers_exist (assembly checked in lean/AFTD/Scratch/in1387/S.lean).

Let G be a graph on Fin n, T a spanning tree of G (a subgraph of G that is a tree), and w, v two real edge weightings that order the edges of G in the same way (w e < w f if and only if v e < v f for all edges e, f of G). If T has minimum total weight among the spanning trees of G for w (its weight equals mst_weight G w), then T has minimum total weight for v as well.
-/

lemma mst_x_reach_split {V : Type*} (H : SimpleGraph V) (a b : V) {u z : V} (p : H.Walk u z) :
    ((H.deleteEdges {s(a, b)}).Reachable a u ∨ (H.deleteEdges {s(a, b)}).Reachable b u) →
    ((H.deleteEdges {s(a, b)}).Reachable a z ∨ (H.deleteEdges {s(a, b)}).Reachable b z) := by
  induction p with
  | nil => exact id
  | @cons u u' z hadj q ih =>
    intro h
    apply ih
    by_cases he : s(u, u') = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨_, h2⟩
      · right; rw [h2]
      · left; rw [h2]
    · have hadj0 : (H.deleteEdges {s(a, b)}).Adj u u' := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hadj, by simpa using he⟩
      rcases h with h | h
      · exact Or.inl (h.trans hadj0.reachable)
      · exact Or.inr (h.trans hadj0.reachable)

lemma mst_x_swap_tree {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (a b x y : V)
    (hxy : ¬ (T.deleteEdges {s(a, b)}).Reachable x y) :
    (T.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge x y).IsTree := by
  have hne : x ≠ y := fun h => hxy (h ▸ SimpleGraph.Reachable.refl _)
  have hle : T.deleteEdges {s(a, b)} ≤ T.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge x y := le_sup_left
  have hadj : (T.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge x y).Adj x y :=
    Or.inr ((SimpleGraph.edge_adj x y x y).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  have split := fun z => mst_x_reach_split T a b (hT.connected.preconnected a z).some
    (Or.inl (SimpleGraph.Reachable.refl _))
  have hab : (T.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge x y).Reachable a b := by
    rcases split x with hx | hx <;> rcases split y with hy | hy
    · exact absurd (hx.symm.trans hy) hxy
    · exact ((hx.mono hle).trans hadj.reachable).trans (hy.mono hle).symm
    · exact ((hy.mono hle).trans hadj.symm.reachable).trans (hx.mono hle).symm
    · exact absurd (hx.symm.trans hy) hxy
  have hall : ∀ z, (T.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge x y).Reachable a z := by
    intro z
    rcases split z with hz | hz
    · exact hz.mono hle
    · exact hab.trans (hz.mono hle)
  have hnonempty := hT.connected.nonempty
  refine { preconnected := fun u v => (hall u).symm.trans (hall v), nonempty := hnonempty,
           isAcyclic := ?_ }
  exact SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hxy
    (SimpleGraph.IsAcyclic.anti (SimpleGraph.deleteEdges_le _) hT.isAcyclic)

open scoped Classical in
lemma mst_x_swap_edgeFinset {n : ℕ} (H : SimpleGraph (Fin n)) (a b x y : Fin n) (hne : x ≠ y) :
    (H.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge x y).edgeFinset =
      insert s(x, y) (H.edgeFinset.erase s(a, b)) := by
  ext e
  refine Sym2.ind (fun p q => ?_) e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj,
    SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj, Finset.mem_insert, Finset.mem_erase,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl (Sym2.eq_iff.mpr h1)
  · rintro (h | ⟨h1, h2⟩)
    · have h' := Sym2.eq_iff.mp h
      refine Or.inr ⟨h', ?_⟩
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
    · exact Or.inl ⟨h2, h1⟩

open scoped Classical in
lemma mst_x_swap_sum {n : ℕ} (u : Sym2 (Fin n) → ℝ) (H : SimpleGraph (Fin n)) (a b x y : Fin n)
    (hab : H.Adj a b) (hxy : ¬H.Adj x y) (hne : x ≠ y) :
    ∑ e ∈ (H.deleteEdges {s(a, b)} ⊔ SimpleGraph.edge x y).edgeFinset, u e =
      ∑ e ∈ H.edgeFinset, u e - u s(a, b) + u s(x, y) := by
  rw [mst_x_swap_edgeFinset H a b x y hne, Finset.sum_insert, Finset.sum_erase_eq_sub]
  · ring
  · rw [SimpleGraph.mem_edgeFinset]; exact hab
  · intro h
    apply hxy
    have := Finset.mem_of_mem_erase h
    rwa [SimpleGraph.mem_edgeFinset] at this

open scoped Classical in
theorem mst_tree_optimal_of_same_edge_order {n : ℕ} (G T : SimpleGraph (Fin n)) (hT : T ≤ G)
    (htree : T.IsTree) (w v : Sym2 (Fin n) → ℝ)
    (hord : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, (w e < w f ↔ v e < v f))
    (hw : (∑ e ∈ T.edgeFinset, w e) = mst_weight G w) :
    (∑ e ∈ T.edgeFinset, v e) = mst_weight G v := by
  have hbdd : ∀ u : Sym2 (Fin n) → ℝ, BddBelow
      { ∑ e ∈ T'.edgeFinset, u e | (T' : SimpleGraph (Fin n)) (_ : T' ≤ G) (_ : T'.IsTree) } := by
    intro u
    apply Set.Finite.bddBelow
    apply Set.Finite.subset
      (Set.finite_range (fun T' : SimpleGraph (Fin n) => ∑ e ∈ T'.edgeFinset, u e))
    rintro _ ⟨T', _, _, rfl⟩
    exact ⟨T', rfl⟩
  have hwle : ∀ T1 : SimpleGraph (Fin n), T1 ≤ G → T1.IsTree →
      ∑ e ∈ T.edgeFinset, w e ≤ ∑ e ∈ T1.edgeFinset, w e := by
    intro T1 h1 h2
    rw [hw]
    unfold mst_weight
    exact csInf_le (hbdd w) ⟨T1, h1, h2, rfl⟩
  have key : ∀ m : ℕ, ∀ T' : SimpleGraph (Fin n), T' ≤ G → T'.IsTree →
      (T'.edgeFinset \ T.edgeFinset).card = m →
      ∑ e ∈ T.edgeFinset, v e ≤ ∑ e ∈ T'.edgeFinset, v e := by
    intro m
    induction m with
    | zero =>
      intro T' h1 h2 hc
      have hsub : T'.edgeFinset ⊆ T.edgeFinset :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc)
      have hcard : T.edgeFinset.card ≤ T'.edgeFinset.card := by
        have e1 := htree.card_edgeFinset
        have e2 := h2.card_edgeFinset
        omega
      rw [Finset.eq_of_subset_of_card_le hsub hcard]
    | succ m ih =>
      intro T' h1 h2 hc
      have hnonempty : (T'.edgeFinset \ T.edgeFinset).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨f, hf⟩ := hnonempty
      revert hf
      refine Sym2.ind (fun x y => ?_) f
      intro hf
      have hf' := Finset.mem_sdiff.mp hf
      have hxy' : T'.Adj x y := by
        have := hf'.1
        rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
      have hxyT : ¬T.Adj x y := by
        intro h
        apply hf'.2
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact h
      have hbr : ¬(T'.deleteEdges {s(x, y)}).Reachable x y :=
        SimpleGraph.isBridge_iff.mp
          (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h2.isAcyclic hxy')
      obtain ⟨p, hp, -⟩ := htree.existsUnique_path x y
      obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart
        {z | (T'.deleteEdges {s(x, y)}).Reachable x z} (SimpleGraph.Reachable.refl _) hbr
      have hd1' : (T'.deleteEdges {s(x, y)}).Reachable x d.fst := hd1
      have hd2' : ¬(T'.deleteEdges {s(x, y)}).Reachable x d.snd := hd2
      have hab : T.Adj d.fst d.snd := d.adj
      have habT' : ¬T'.Adj d.fst d.snd := by
        intro h
        apply hd2'
        have hadj0 : (T'.deleteEdges {s(x, y)}).Adj d.fst d.snd := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨h, ?_⟩
          intro heq
          rw [Set.mem_singleton_iff] at heq
          apply hxyT
          have h3 : s(d.fst, d.snd) ∈ T.edgeSet := hab
          rw [heq] at h3
          exact h3
        exact hd1'.trans hadj0.reachable
      have hnr : ¬(T.deleteEdges {s(d.fst, d.snd)}).Reachable x y := by
        rintro ⟨q⟩
        have hq := (q.mapLe (SimpleGraph.deleteEdges_le _)).bypass_isPath
        have heq := htree.isAcyclic.path_unique ⟨p, hp⟩ ⟨_, hq⟩
        have hpe : p = (q.mapLe (SimpleGraph.deleteEdges_le _)).bypass := congrArg Subtype.val heq
        have hmem : s(d.fst, d.snd) ∈ p.edges := List.mem_map_of_mem (f := SimpleGraph.Dart.edge) hd
        rw [hpe] at hmem
        have h3 := SimpleGraph.Walk.edges_bypass_subset_edges _ hmem
        rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at h3
        have h4 := q.edges_subset_edgeSet h3
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj] at h4
        exact h4.2 rfl
      have hne' : x ≠ y := hxy'.ne
      have hT1 := mst_x_swap_tree T htree d.fst d.snd x y hnr
      have hT1G : T.deleteEdges {s(d.fst, d.snd)} ⊔ SimpleGraph.edge x y ≤ G := by
        apply sup_le ((SimpleGraph.deleteEdges_le _).trans hT)
        intro p' q' h
        rw [SimpleGraph.edge_adj] at h
        rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1 hxy'
        · exact (h1 hxy').symm
      have hw1 : ∑ e ∈ T.edgeFinset, w e ≤
          ∑ e ∈ T.edgeFinset, w e - w s(d.fst, d.snd) + w s(x, y) := by
        have h := hwle _ hT1G hT1
        rw [← mst_x_swap_sum w T d.fst d.snd x y hab hxyT hne']
        convert h
      have hvef : v s(d.fst, d.snd) ≤ v s(x, y) := by
        by_contra hlt
        rw [not_le] at hlt
        have := (hord s(x, y) (h1 hxy') s(d.fst, d.snd) (hT hab)).mpr hlt
        linarith
      have hnr' : ¬(T'.deleteEdges {s(x, y)}).Reachable d.fst d.snd :=
        fun h => hd2' (hd1'.trans h)
      have hT2 := mst_x_swap_tree T' h2 x y d.fst d.snd hnr'
      have hT2G : T'.deleteEdges {s(x, y)} ⊔ SimpleGraph.edge d.fst d.snd ≤ G := by
        apply sup_le ((SimpleGraph.deleteEdges_le _).trans h1)
        intro p' q' h
        rw [SimpleGraph.edge_adj] at h
        rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hT hab
        · exact (hT hab).symm
      have hsum2 := mst_x_swap_sum v T' x y d.fst d.snd hxy' habT' hab.ne
      have hcard2 : ((T'.deleteEdges {s(x, y)} ⊔ SimpleGraph.edge d.fst d.snd).edgeFinset \
          T.edgeFinset).card = m := by
        have hset : (T'.deleteEdges {s(x, y)} ⊔ SimpleGraph.edge d.fst d.snd).edgeFinset \
            T.edgeFinset = (T'.edgeFinset \ T.edgeFinset).erase s(x, y) := by
          rw [mst_x_swap_edgeFinset T' x y d.fst d.snd hab.ne]
          have habm : s(d.fst, d.snd) ∈ T.edgeFinset := by
            rw [SimpleGraph.mem_edgeFinset]; exact hab
          ext e
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨h | ⟨h3, h4⟩, h5⟩
            · exact absurd (h ▸ habm) h5
            · exact ⟨h3, h4, h5⟩
          · rintro ⟨h3, h4, h5⟩
            exact ⟨Or.inr ⟨h3, h4⟩, h5⟩
        rw [hset, Finset.card_erase_of_mem hf, hc]
        rfl
      have hih : ∑ e ∈ T.edgeFinset, v e ≤
          ∑ e ∈ T'.edgeFinset, v e - v s(x, y) + v s(d.fst, d.snd) := by
        have h := ih _ hT2G hT2 (by convert hcard2)
        rw [← hsum2]
        convert h
      linarith
  unfold mst_weight
  apply le_antisymm
  · refine le_csInf ⟨∑ e ∈ T.edgeFinset, v e, T, hT, htree, rfl⟩ ?_
    rintro _ ⟨T', h1, h2, rfl⟩
    exact key _ T' h1 h2 rfl
  · exact csInf_le (hbdd v) ⟨T, hT, htree, rfl⟩
