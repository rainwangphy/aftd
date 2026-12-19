import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutVertexSeparatesIntoTwoSmallerRootedGraphs
import AFTD.Kb.Tcs.RootedExteriorShoreIso
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.GraphGlueConnectedInducedCount
import AFTD.Kb.Tcs.GraphGlueRootedCountProduct
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutEndGadgetConnectedCount
import AFTD.Kb.Tcs.GraphGlueRootedSetConnectedIff
import AFTD.Kb.Tcs.CutVertexCountInvariantUnderIsomorphism
import AFTD.Kb.Tcs.GraphGlueCutVertexCountGeneral
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountIso
import AFTD.Kb.Tcs.GlueVertexCardAddOne
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.CutVertexCount

/-!
# rooted_exterior_cut_split

Topic: graphs   Node: 25ba6e84df36

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

Splitting a nontrivial connected rooted graph T at a cut root gives two nontrivial connected rooted graphs H and K. Their orders sum to the order of T plus one. Their numbers of cuts away from the root add, their rooted counts multiply, and the total count is the sum of their totals minus one plus the product of their rooted counts minus one each.
-/

open CycleCut1491 CycleCut1491.Word CutSeparator1491 in
theorem rooted_exterior_cut_split (T : CycleCut1491.Word.RootedGraph)
    (hg : T.graph.Connected) (hn : 2 ≤ Fintype.card T.V)
    (ht : T.root ∈ CycleCut1491.cuts T.graph) :
    ∃ H K : CycleCut1491.Word.RootedGraph, H.graph.Connected ∧ K.graph.Connected ∧
      2 ≤ Fintype.card H.V ∧ 2 ≤ Fintype.card K.V ∧
      Fintype.card T.V + 1 = Fintype.card H.V + Fintype.card K.V ∧
      away T = away H + away K ∧
      (connected_vertex_subset_count T.graph : ℤ) = (connected_vertex_subset_count H.graph : ℤ) +
        (connected_vertex_subset_count K.graph : ℤ) - 1 +
        ((connected_vertex_subset_count_through H.graph H.root : ℤ)-1) *
        ((connected_vertex_subset_count_through K.graph K.root : ℤ)-1) ∧
      connected_vertex_subset_count_through T.graph T.root =
        connected_vertex_subset_count_through H.graph H.root *
        connected_vertex_subset_count_through K.graph K.root := by
  classical
  let G := T.graph
  let r := T.root
  haveI : Nontrivial T.V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have ho := exists_ne r
  have hcut := (mem_cuts G r).mp ht
  obtain ⟨S,hr,⟨a,ha⟩,⟨b,hbr,hbs⟩,hs⟩ := shores G r ho hcut
  let H := legr G S r
  let K := regr G S r hr
  obtain ⟨e,er⟩ := rooted_exterior_shore_iso G S r hr hs
  have hc := e.connected_iff.mpr hg
  have hh := (graph_glue_rooted_set_connected_iff H.graph K.graph H.root K.root Set.univ (by trivial)).1
    ((full_iff _).2 hc)
  change (H.graph.induce Set.univ).Connected ∧ (K.graph.induce Set.univ).Connected at hh
  have hH : valid H := ⟨(full_iff _).1 hh.1,⟨⟨a,Or.inr ha⟩,fun h => hr ((show a=r from congrArg Subtype.val h) ▸ ha)⟩⟩
  have hK : valid K := ⟨(full_iff _).1 hh.2,⟨⟨b,hbs⟩,fun h => hbr (congrArg Subtype.val h)⟩⟩
  obtain ⟨u,hu⟩ := hH.2
  obtain ⟨v,hv⟩ := hK.2
  refine ⟨H,K,hH.1,hK.1,Fintype.one_lt_card_iff.mpr ⟨u,_,hu⟩,
    Fintype.one_lt_card_iff.mpr ⟨v,_,hv⟩,?_,?_,?_,?_⟩
  · exact (congrArg (· + 1) (Fintype.card_congr e.toEquiv.symm)).trans
      (glue_vertex_card_add_one (V:=H.V) K.root)
  · have hx := (cut_vertex_count_invariant_under_isomorphism _ _ e.symm).trans
      (graph_glue_cut_vertex_count_general H.graph K.graph H.root K.root hH.1 hK.1 hH.2 hK.2)
    change (cuts T.graph).card = away H + away K + 1 at hx
    change ((cuts T.graph).erase T.root).card = _
    rw [Finset.card_erase_of_mem ht,hx,Nat.add_sub_cancel]
  · exact (congrArg Nat.cast (connected_vertex_subset_count_iso _ _ e.symm)).trans
      (graph_glue_connected_induced_count H.graph K.graph H.root K.root)
  · have hx := rooted_iso _ _ e (Sum.inl H.root)
    change e (Sum.inl H.root) = T.root at er
    rw [er,graph_glue_rooted_count_product] at hx
    exact hx.symm
