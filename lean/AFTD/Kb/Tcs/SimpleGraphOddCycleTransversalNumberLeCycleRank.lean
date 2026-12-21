import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphOddCycleTransversalNumber

/-!
# simple_graph_odd_cycle_transversal_number_le_cycle_rank

Topic: graphs   Node: 0ddfc211a8dd

Provenance: helper lemma. arXiv:2612.26071 Theorem 6.1

For every finite connected simple graph G with decidable adjacency, the odd cycle transversal number simple_graph_odd_cycle_transversal_number G is at most the cycle rank (G.edgeFinset.card : ℤ) - Fintype.card V + 1.
-/

/-- The odd cycle transversal number is bounded above by the cycle rank for any connected finite graph. -/
theorem simple_graph_odd_cycle_transversal_number_le_cycle_rank
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (simple_graph_odd_cycle_transversal_number G : ℤ) ≤ (G.edgeFinset.card : ℤ) - Fintype.card V + 1 := by
  classical
  rcases hconn.exists_isTree_le with ⟨T, hTG, hTree⟩
  let E_rem := G.edgeFinset \ T.edgeFinset
  let S : Finset V := E_rem.image (fun e => (Quot.out e).1)
  have hS_mem : ∀ e ∈ E_rem, (Quot.out e).1 ∈ S := by
    intro e he
    exact Finset.mem_image_of_mem _ he
  have hsub : (G.induce (Sᶜ : Set V)) ≤ (T.induce (Sᶜ : Set V)) := by
    intro u v hadj
    rw [SimpleGraph.induce_adj] at hadj ⊢
    by_contra hT
    have heG : s(u.val, v.val) ∈ G.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]
      exact hadj
    have heT : s(u.val, v.val) ∉ T.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]
      exact hT
    have hdiff : s(u.val, v.val) ∈ E_rem :=
      Finset.mem_sdiff.mpr ⟨heG, heT⟩
    have hw_in_S := hS_mem _ hdiff
    have hw_mem : (Quot.out (s(u.val, v.val))).1 ∈ s(u.val, v.val) := by
      have h := Quot.out_eq (s(u.val, v.val))
      have hmem : (Quot.out (s(u.val, v.val))).1 ∈ Quot.mk (Sym2.Rel V) (Quot.out (s(u.val, v.val))) :=
        Sym2.mem_mk_left _ _
      rw [h] at hmem
      exact hmem
    rw [Sym2.mem_iff] at hw_mem
    rcases hw_mem with hw | hw
    · have hu : u.val ∈ (Sᶜ : Set V) := u.2
      rw [Set.mem_compl_iff, Finset.mem_coe] at hu
      rw [hw] at hw_in_S
      exact hu hw_in_S
    · have hv : v.val ∈ (Sᶜ : Set V) := v.2
      rw [Set.mem_compl_iff, Finset.mem_coe] at hv
      rw [hw] at hw_in_S
      exact hv hw_in_S
  have hbip_T : (T.induce (Sᶜ : Set V)).IsBipartite :=
    SimpleGraph.Colorable.of_hom (SimpleGraph.Embedding.induce (Sᶜ : Set V)).toHom hTree.isBipartite
  have hbip_G : (G.induce (Sᶜ : Set V)).IsBipartite :=
    SimpleGraph.Colorable.mono_left hsub hbip_T
  have htau_le_S : simple_graph_odd_cycle_transversal_number G ≤ S.card := by
    unfold simple_graph_odd_cycle_transversal_number
    apply Nat.sInf_le
    exact ⟨S, hbip_G, rfl⟩
  have hS_le_E : S.card ≤ E_rem.card := Finset.card_image_le
  have hT_sub_G : T.edgeFinset ⊆ G.edgeFinset :=
    SimpleGraph.edgeFinset_subset_edgeFinset.mpr hTG
  have hE_rem_card : (E_rem.card : ℤ) = (G.edgeFinset.card : ℤ) - (T.edgeFinset.card : ℤ) := by
    exact Finset.cast_card_sdiff hT_sub_G
  have htree_card : T.edgeFinset.card + 1 = Fintype.card V :=
    SimpleGraph.IsTree.card_edgeFinset hTree
  have htree_cast : (T.edgeFinset.card : ℤ) + 1 = Fintype.card V := by
    exact_mod_cast htree_card
  omega
