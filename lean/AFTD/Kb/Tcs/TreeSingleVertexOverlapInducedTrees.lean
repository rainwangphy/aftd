import AFTD.Prelude

/-!
# tree_single_vertex_overlap_induced_trees

Topic: algorithms   Node: 2c8cb8aa7673

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

If a finite tree has two vertex sets covering its vertices, meeting in exactly one vertex, and every edge lies within a set, then the two induced graphs are trees.
-/

open scoped Classical
open Finset

private lemma forest_edges_le_tree_1390 {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) : G.edgeFinset.card + 1 ≤ Fintype.card V := by
  have htop : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  obtain ⟨T,hGT,_,hT⟩ := htop.exists_isTree_le_of_le_of_isAcyclic (le_top : G ≤ ⊤) hG
  have hcount := hT.card_edgeFinset
  have hle : G.edgeFinset.card ≤ T.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hGT)
  omega

private lemma forest_maximal_edges_is_tree_1390 {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic)
    (he : G.edgeFinset.card + 1 = Fintype.card V) : G.IsTree := by
  have htop : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  obtain ⟨T,hGT,_,hT⟩ := htop.exists_isTree_le_of_le_of_isAcyclic (le_top : G ≤ ⊤) hG
  have hcount := hT.card_edgeFinset
  have heq : G.edgeFinset = T.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hGT)
    omega
  have h : G = T := SimpleGraph.edgeFinset_inj.mp heq
  simpa [h] using hT

private lemma forest_parts_equal_card_is_tree_1390 {V W : Type*}
    [Fintype V] [Fintype W] [Nonempty V] [Nonempty W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.IsAcyclic) (hH : H.IsAcyclic)
    (hc : G.edgeFinset.card + H.edgeFinset.card + 2 = Fintype.card V + Fintype.card W) :
    G.IsTree ∧ H.IsTree := by
  have g := forest_edges_le_tree_1390 G hG
  have h := forest_edges_le_tree_1390 H hH
  exact ⟨forest_maximal_edges_is_tree_1390 G hG (by omega),
         forest_maximal_edges_is_tree_1390 H hH (by omega)⟩

private lemma tree_comap_parts_are_trees_of_count_1390 {Z V W : Type*}
    [Fintype Z] [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    [DecidableEq Z] [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph Z) (f : V ↪ Z) (g : W ↪ Z) (hT : T.IsTree)
    (hVertices : Fintype.card Z + 1 = Fintype.card V + Fintype.card W)
    (hEdges : (T.comap f).edgeFinset.card + (T.comap g).edgeFinset.card = T.edgeFinset.card) :
    (T.comap f).IsTree ∧ (T.comap g).IsTree := by
  refine forest_parts_equal_card_is_tree_1390 (T.comap f) (T.comap g)
    (hT.isAcyclic.of_comap f) (hT.isAcyclic.of_comap g) ?_
  have h := hT.card_edgeFinset
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hEdges hVertices h ⊢
  omega

private lemma induce_edge_counts_of_single_overlap_1390 {Z : Type*} [Fintype Z] [DecidableEq Z]
    (T : SimpleGraph Z) (A B : Finset Z) (r : Z) (hab : A ∩ B = {r})
    (cover : ∀ u v, T.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) :
    (T.induce (↑A : Set Z)).edgeFinset.card + (T.induce (↑B : Set Z)).edgeFinset.card =
      T.edgeFinset.card := by
  let EA := T.edgeFinset ∩ A.sym2
  let EB := T.edgeFinset ∩ B.sym2
  have hd : Disjoint EA EB := by
    apply Finset.disjoint_left.mpr
    intro e hA hB
    have he : e ∈ T.edgeFinset := (Finset.mem_inter.mp hA).1
    have hAs := (Finset.mem_inter.mp hA).2
    have hBs := (Finset.mem_inter.mp hB).2
    induction e using Sym2.inductionOn with
    | hf x y =>
      have a := Finset.mk_mem_sym2_iff.mp hAs
      have b := Finset.mk_mem_sym2_iff.mp hBs
      have ex : x = r := by
        have hx : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨a.1,b.1⟩
        simpa [hab] using hx
      have ey : y = r := by
        have hy : y ∈ A ∩ B := Finset.mem_inter.mpr ⟨a.2,b.2⟩
        simpa [hab] using hy
      have adj := (T.mem_edgeFinset).mp he
      subst x
      subst y
      exact adj.ne rfl
  have hunion : EA ∪ EB = T.edgeFinset := by
    ext e
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h <;> exact (Finset.mem_inter.mp h).1
    · intro he
      induction e using Sym2.inductionOn with
      | hf x y =>
        have adj := (T.mem_edgeFinset).mp he
        rcases cover x y adj with a | b
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he, Finset.mk_mem_sym2_iff.mpr a⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he, Finset.mk_mem_sym2_iff.mpr b⟩)
  have hc := Finset.card_union_of_disjoint hd
  rw [hunion] at hc
  have hA := congrArg Finset.card (SimpleGraph.map_edgeFinset_induce (G := T) (s := (↑A : Set Z)))
  have hB := congrArg Finset.card (SimpleGraph.map_edgeFinset_induce (G := T) (s := (↑B : Set Z)))
  simp only [Finset.card_map, Finset.toFinset_coe] at hA hB
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hA hB hc ⊢
  change Nat.card (T.induce (↑A : Set Z)).edgeSet = EA.card at hA
  change Nat.card (T.induce (↑B : Set Z)).edgeSet = EB.card at hB
  omega

theorem tree_single_vertex_overlap_induced_trees {Z : Type*} [Fintype Z] [DecidableEq Z]
    (T : SimpleGraph Z) (hT : T.IsTree) (A B : Finset Z) (r : Z)
    (hu : A ∪ B = Finset.univ) (hi : A ∩ B = {r})
    (cover : ∀ u v, T.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) :
    (T.induce (↑A : Set Z)).IsTree ∧ (T.induce (↑B : Set Z)).IsTree := by
  have hr : r ∈ A ∩ B := by rw [hi]; simp
  have ha : r ∈ A := (Finset.mem_inter.mp hr).1
  have hb : r ∈ B := (Finset.mem_inter.mp hr).2
  letI : Nonempty (↑A : Set Z) := ⟨⟨r,ha⟩⟩
  letI : Nonempty (↑B : Set Z) := ⟨⟨r,hb⟩⟩
  have hv : Fintype.card Z + 1 = Fintype.card (↑A : Set Z) + Fintype.card (↑B : Set Z) := by
    have h := Finset.card_union_add_card_inter A B
    rw [hu,hi,Finset.card_univ,Finset.card_singleton] at h
    simpa using h
  exact tree_comap_parts_are_trees_of_count_1390 T (Function.Embedding.subtype (· ∈ (↑A : Set Z)))
    (Function.Embedding.subtype (· ∈ (↑B : Set Z))) hT hv
    (induce_edge_counts_of_single_overlap_1390 T A B r hi cover)
