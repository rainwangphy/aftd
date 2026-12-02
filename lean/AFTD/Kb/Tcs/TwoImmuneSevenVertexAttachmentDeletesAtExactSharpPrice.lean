import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.TwoRootBalancedSplitFollowsFromTheSixteenReducedOrders
import AFTD.Kb.Tcs.GraphHasDCut

/-!
# two_immune_seven_vertex_attachment_deletes_at_exact_sharp_price

Topic: graphs   Node: 18ea1e4b8169

Provenance: helper lemma. Original step toward OP-2092, Question 1 of arXiv:2611.26556.

Suppose a finite simple 2-immune graph has three vertices whose neighborhoods are one fixed outside vertex p and the same four other vertices, and the neighborhoods of those four vertices consist precisely of the three. Removing the seven vertices preserves 2-immunity and subtracts exactly fifteen edges and seven vertices.
-/

open scoped Classical in
theorem two_immune_seven_vertex_attachment_deletes_at_exact_sharp_price {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (imm : graph_is_d_immune G 2) (C U : Finset V) (p : V)
    (apart : Disjoint C U) (pc : p∉C) (pu : p∉U) (cs : C.card=3) (us : U.card=4)
    (rows : ∀ i∈C, G.neighborFinset i=insert p U) (leaves : ∀ i∈U, G.neighborFinset i=C) :
    let K := G.induce (↑((C ∪ U)ᶜ) : Set V)
    graph_is_d_immune K 2 ∧ K.edgeFinset.card+15=G.edgeFinset.card ∧
      Fintype.card (↑((C ∪ U)ᶜ) : Set V)+7=Fintype.card V := by
  classical
  let E := (C∪U)ᶜ
  have pe : p∈E := Finset.mem_compl.mpr (fun m => (Finset.mem_union.mp m).elim pc pu)
  obtain ⟨order,edges,boundary⟩ := RootPeel2092.peel_counts G C U p apart pc pu cs us rows leaves
  refine ⟨?_,edges,order⟩
  rintro ⟨T,cut⟩
  obtain ⟨T',_,_,cut'⟩ := RootPeel2092.lift_cut G E ⟨p,pe⟩ boundary T cut
  exact imm ⟨T',cut'⟩
