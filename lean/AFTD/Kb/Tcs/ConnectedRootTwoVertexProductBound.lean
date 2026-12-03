import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support

/-!
# connected_root_two_vertex_product_bound

Topic: graphs   Node: cd8524f927fd

Provenance: helper lemma. Two-root connected-set injection for the terminal-block reduction toward arXiv:2612.00029, Conjecture 1.

For a finite connected graph and distinct roots r,z, write h_r and h_z for the numbers of connected induced vertex sets containing each root, and g for the number containing both. Then h_z+g^2≤g(h_r+1).
-/

private theorem ggrprod_connected_root_bridge_choice
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r z : V) (hG : G.Connected) (S : Finset V)
    (hz : z ∈ S) (hr : r ∉ S) (hS : (G.induce (S : Set V)).Connected) :
    ∃ U : Finset V, r ∈ U ∧ Disjoint U S ∧
      (G.induce (U : Set V)).Connected ∧
      (G.induce ((S ∪ U : Finset V) : Set V)).Connected := by
  classical
  obtain ⟨p,hp⟩ := hG.exists_isPath r z
  have hinter : {x ∈ S | x ∈ p.support}.Nonempty := by
    refine ⟨z,Finset.mem_filter.mpr ⟨hz,?_⟩⟩
    exact p.end_mem_support
  obtain ⟨w,hwS,hwP,hfirst⟩ := p.exists_mem_support_forall_mem_support_imp_eq S hinter
  let q := p.takeUntil w hwP
  have hqpath : q.IsPath := hp.takeUntil hwP
  have hne : r ≠ w := by
    intro eq
    exact hr (eq ▸ hwS)
  have hq : ¬q.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  let U : Finset V := q.dropLast.support.toFinset
  have hw_not : w ∉ q.dropLast.support := by
    have hn := hqpath.support_nodup
    rw [← q.support_dropLast_concat hq] at hn
    simp only [List.nodup_append,List.nodup_singleton,and_true,List.mem_singleton] at hn
    intro hw
    exact (hn.2.2 w hw w rfl) rfl
  have hdisj : Disjoint U S := by
    apply Finset.disjoint_left.mpr
    intro a haU haS
    have haQdrop : a ∈ q.dropLast.support := by simpa [U] using haU
    have haQ : a ∈ q.support := by
      rw [←q.support_dropLast_concat hq]
      exact List.mem_append_left _ haQdrop
    have haeq : a=w := hfirst a haS haQ
    exact hw_not (haeq ▸ haQdrop)
  have hroot : r ∈ U := by
    simpa [U] using q.dropLast.start_mem_support
  have hUconn : (G.induce (U : Set V)).Connected := by
    have hset : (U : Set V) = {v | v ∈ q.dropLast.support} := by
      ext v
      simp [U]
    rw [hset]
    exact q.dropLast.connected_induce_support
  have hpen : q.penultimate ∈ (U : Set V) := by
    simpa [U] using q.dropLast.end_mem_support
  have hcross : G.Adj q.penultimate w := q.adj_penultimate hq
  have hunion : (G.induce ((U : Set V) ∪ (S : Set V))).Connected :=
    G.connected_induce_union hUconn.preconnected hS.preconnected hpen hwS hcross
  refine ⟨U,hroot,hdisj,hUconn,?_⟩
  have hset : ((S ∪ U : Finset V) : Set V) = (U : Set V) ∪ (S : Set V) := by
    ext v
    simp [or_comm]
  rw [hset]
  exact hunion

theorem connected_root_two_vertex_product_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r z : V) (hG : G.Connected) (hne : r ≠ z) :
    connected_vertex_subset_count_through G z +
      (connected_vertex_subset_count_through_two G r z)^2 ≤
    connected_vertex_subset_count_through_two G r z *
      (connected_vertex_subset_count_through G r + 1) := by
  classical
  let A : Finset (Finset V) := Finset.univ.filter (fun S =>
    z∈S ∧ r∉S ∧ (G.induce (S : Set V)).Connected)
  let B : Finset (Finset V) := Finset.univ.filter (fun S =>
    r∈S ∧ z∉S ∧ (G.induce (S : Set V)).Connected)
  let C : Finset (Finset V) := Finset.univ.filter (fun S =>
    r∈S ∧ z∈S ∧ (G.induce (S : Set V)).Connected)
  have hex : ∀ S ∈ A, ∃ U : Finset V, r ∈ U ∧ Disjoint U S ∧
      (G.induce (U : Set V)).Connected ∧
      (G.induce ((S ∪ U : Finset V) : Set V)).Connected := by
    intro S hS
    have hs : z∈S ∧ r∉S ∧ (G.induce (S : Set V)).Connected := by simpa [A] using hS
    exact ggrprod_connected_root_bridge_choice G r z hG S hs.1 hs.2.1 hs.2.2
  choose U hU using hex
  let f : A → ↑(B.product C) := fun ⟨S,hS⟩ =>
    ⟨(U S hS,S ∪ U S hS), by
      have hs : z∈S ∧ r∉S ∧ (G.induce (S : Set V)).Connected := by simpa [A] using hS
      have hu := hU S hS
      apply Finset.mem_product.mpr
      constructor
      · simp only [B,Finset.mem_filter,Finset.mem_univ,true_and]
        refine ⟨hu.1,?_,hu.2.2.1⟩
        intro hzU
        exact (Finset.disjoint_left.mp hu.2.1) hzU hs.1
      · simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨Finset.mem_union_right S hu.1,Finset.mem_union_left (U S hS) hs.1,hu.2.2.2⟩⟩
  have hfinj : Function.Injective f := by
    intro ⟨S,hS⟩ ⟨T,hT⟩ heq
    have pairEq := congrArg Subtype.val heq
    have hUeq : U S hS = U T hT := congrArg Prod.fst pairEq
    have hSeq : S∪U S hS = T∪U T hT := congrArg Prod.snd pairEq
    have hSrec : (S∪U S hS) \ U S hS = S := by
      rw [Finset.union_sdiff_self,Finset.sdiff_eq_self_of_disjoint (hU S hS).2.1.symm]
    have hTrec : (T∪U T hT) \ U T hT = T := by
      rw [Finset.union_sdiff_self,Finset.sdiff_eq_self_of_disjoint (hU T hT).2.1.symm]
    apply Subtype.ext
    calc
      S = (S∪U S hS) \ U S hS := hSrec.symm
      _ = (T∪U T hT) \ U T hT := by rw [hSeq,hUeq]
      _ = T := hTrec
  have hbound : A.card ≤ B.card*C.card := by
    rw [←Finset.card_product]
    exact Finset.card_le_card_of_injective hfinj
  have hC : connected_vertex_subset_count_through_two G r z = C.card := by
    unfold connected_vertex_subset_count_through_two C
    apply congrArg Finset.card
    ext S
    simp
  let Tz : Finset (Finset V) := Finset.univ.filter (fun S => z∈S ∧ (G.induce (S : Set V)).Connected)
  let Tr : Finset (Finset V) := Finset.univ.filter (fun S => r∈S ∧ (G.induce (S : Set V)).Connected)
  have hZ : connected_vertex_subset_count_through G z = A.card+C.card := by
    have hp := Finset.card_filter_add_card_filter_not (s:=Tz) (fun S => r∈S)
    have hpos : (Tz.filter (fun S => r∈S)).card = C.card := by
      apply congrArg Finset.card
      ext S
      simp only [Tz,C,Finset.mem_filter,Finset.mem_univ,true_and]
      tauto
    have hneg : (Tz.filter (fun S => r∉S)).card = A.card := by
      apply congrArg Finset.card
      ext S
      simp only [Tz,A,Finset.mem_filter,Finset.mem_univ,true_and]
      tauto
    have htot : Tz.card = connected_vertex_subset_count_through G z := by
      unfold connected_vertex_subset_count_through
      apply congrArg Finset.card
      ext S
      simp [Tz]
    rw [hpos,hneg,htot] at hp
    omega
  have hR : connected_vertex_subset_count_through G r = B.card+C.card := by
    have hp := Finset.card_filter_add_card_filter_not (s:=Tr) (fun S => z∈S)
    have hpos : (Tr.filter (fun S => z∈S)).card = C.card := by
      apply congrArg Finset.card
      ext S
      simp only [Tr,C,Finset.mem_filter,Finset.mem_univ,true_and]
      tauto
    have hneg : (Tr.filter (fun S => z∉S)).card = B.card := by
      apply congrArg Finset.card
      ext S
      simp only [Tr,B,Finset.mem_filter,Finset.mem_univ,true_and]
      tauto
    have htot : Tr.card = connected_vertex_subset_count_through G r := by
      unfold connected_vertex_subset_count_through
      apply congrArg Finset.card
      ext S
      simp [Tr]
    rw [hpos,hneg,htot] at hp
    omega
  rw [hZ,hR,hC]
  nlinarith only [hbound]
