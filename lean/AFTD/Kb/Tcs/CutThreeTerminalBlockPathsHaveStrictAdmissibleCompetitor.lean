import AFTD.Prelude
import AFTD.Kb.Tcs.CutThreeTerminalBlockPathsHaveStrictChainCompetitor
import AFTD.Kb.Tcs.GraphGlueCutVertexCountGeneral
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.GlueVertexCardAddOne
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.CutChainGraph
import AFTD.Kb.Tcs.V

/-!
# cut_three_terminal_block_paths_have_strict_admissible_competitor

Topic: graphs   Node: a165859e7623

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

For any three-arm core, the explicit chain competitor is connected, has exactly the same number of vertices and cut vertices, and has strictly fewer connected induced vertex sets.
-/

section
namespace ThreeArm1491
open CycleCut1491 CycleCut1491.Word CoreCut1491
theorem star_shape (k : ℕ) (G : SimpleGraph (Fin k)) (hG : G.Connected)
    (hdel : ∀v:Fin k,(G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (u v w : Fin k) (huv : u≠v) (hvw : v≠w) (huw : u≠w)
    (A B C : RootedGraph) (hA : valid A) (hB : valid B) (hC : valid C) :
    let T := pack G u v w A B C
    T.graph.Connected ∧ Fintype.card T.V+3=k+Fintype.card A.V+Fintype.card B.V+Fintype.card C.V ∧
    cut_vertex_count T.graph=away A+away B+away C+3 := by
  classical
  let U := graph_glue_at_root G A.graph u A.root
  let V' := graph_glue_at_root U B.graph (Sum.inl v) B.root
  have he : cuts G=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi; exact ((mem_cuts G i).1 hi) (hdel i)
  have hU := join_conn G A.graph u A.root hG hA.1
  have hV := join_conn U B.graph (Sum.inl v) B.root hU hB.1
  have hT := join_conn V' C.graph (Sum.inl (Sum.inl w)) C.root hV hC.1
  have ha := glue_vertex_card_add_one (V:=Fin k) A.root
  have hb := glue_vertex_card_add_one (V:=Fin k ⊕ {z:A.V // z≠A.root}) B.root
  have hc := glue_vertex_card_add_one (V:=(Fin k ⊕ {z:A.V // z≠A.root}) ⊕ {z:B.V // z≠B.root}) C.root
  rw [Fintype.card_fin] at ha
  change Fintype.card (pack G u v w A B C).V+1=_ at hc
  have c1 := glue_cut_formula G A.graph u A.root hG hA.1 ⟨v,huv.symm⟩ hA.2
  have c2 := glue_cut_formula U B.graph (Sum.inl v) B.root hU hB.1
    ⟨Sum.inl u,fun h => huv (Sum.inl.inj h)⟩ hB.2
  have c3 := glue_cut_formula V' C.graph (Sum.inl (Sum.inl w)) C.root hV hC.1
    ⟨Sum.inl (Sum.inl u),fun h => huw (Sum.inl.inj (Sum.inl.inj h))⟩ hC.2
  have nv : Sum.inl v ∉ cuts U := by rw [left_cut G A.graph u v A.root huv.symm hA.1,he]; simp
  have nw : Sum.inl (Sum.inl w) ∉cuts V' := by
    rw [left_cut U B.graph (Sum.inl v) (Sum.inl w) B.root (fun h => hvw (Sum.inl.inj h).symm) hB.1,
      left_cut G A.graph u w A.root huw.symm hA.1,he]; simp
  rw [he] at c1
  simp only [Finset.erase_empty,Finset.card_empty,zero_add] at c1
  rw [Finset.erase_eq_of_notMem nv] at c2
  change cut_vertex_count V'=cut_vertex_count U+away B+1 at c2
  change cut_vertex_count U=away A+1 at c1
  rw [c1] at c2
  rw [Finset.erase_eq_of_notMem nw] at c3
  change cut_vertex_count (pack G u v w A B C).graph=cut_vertex_count V'+away C+1 at c3
  rw [c2] at c3
  change cut_vertex_count (pack G u v w A B C).graph=((away A+1)+away B+1)+away C+1 at c3
  exact ⟨hT,by omega,by omega⟩

theorem arm_shape (a len : ℕ) (ha : 2 ≤ a) : valid (arm a ha len) ∧ away (arm a ha len)=len ∧
    Fintype.card (arm a ha len).V=a+len := by
  have h := folds_valid (first a ha) (start_valid a ha).1 (List.replicate len bridge)
  rw [(start_valid a ha).2,List.length_replicate,zero_add] at h
  have hh := fold_size (first a ha) (List.replicate len bridge)
  change Fintype.card (arm a ha len).V=Fintype.card (Fin a)+_+_ at hh
  rw [Fintype.card_fin,List.length_replicate,mass_bridges,add_zero] at hh
  exact ⟨h.1,h.2,hh⟩

theorem admissible_star (k : ℕ) (hk : 3 ≤ k) (G : SimpleGraph (Fin k)) (hG : G.Connected)
    (hdel : ∀v:Fin k,(G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (u v w : Fin k) (huv : u≠v) (hvw : v≠w) (huw : u≠w)
    (a p q l m j : ℕ) (ha : 2 ≤ a) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpa : p ≤ a) (hqa : q ≤ a) :
    let T := pack G u v w (arm a ha l) (arm p hp m) (arm q hq j)
    let b := k+p+q-4
    ∃hb : 2 ≤ b,
      let C := graphPath a b ha hb (List.replicate (l+m+j+2) bridge)
      T.graph.Connected ∧ C.graph.Connected ∧ Fintype.card C.V=Fintype.card T.V ∧
      cut_vertex_count C.graph=cut_vertex_count T.graph ∧
      connected_vertex_subset_count C.graph < connected_vertex_subset_count T.graph := by
  let T := pack G u v w (arm a ha l) (arm p hp m) (arm q hq j)
  let b := k+p+q-4
  let t := l+m+j
  let n := k+(a-1)+(p-1)+(q-1)+l+m+j
  have hb : 2 ≤ b := by dsimp [b]; omega
  let C := graphPath a b ha hb (List.replicate (t+2) bridge)
  have A := arm_shape a l ha
  have B := arm_shape p m hp
  have D := arm_shape q j hq
  have hs := star_shape k G hG hdel u v w huv hvw huw _ _ _ A.1 B.1 D.1
  change T.graph.Connected ∧ _ at hs
  obtain ⟨ht,hsize,hcuts⟩ := hs
  rw [A.2.1,B.2.1,D.2.1] at hcuts
  rw [A.2.2,B.2.2,D.2.2] at hsize
  have hC := path_cuts a b ha hb (List.replicate (t+2) bridge)
  have len := path_size a b ha hb (List.replicate (t+2) bridge)
  simp only [List.length_replicate,mass_bridges,add_zero] at hC len
  have hpure := pure_indexed a b (t+2) n ha hb (by omega) (by dsimp [b,t,n]; omega)
  have hh := graph_obj a b ha hb (List.replicate (t+2) bridge)
  have he : connected_vertex_subset_count C.graph=connected_vertex_subset_count (cut_chain_graph n (t+3) a b) := by
    exact_mod_cast hh.trans hpure.symm
  have hlt := strict_chain k hk G hG hdel u v w huv hvw huw a p q l m j ha hp hq hpa hqa
  change connected_vertex_subset_count (cut_chain_graph n (t+3) a b) < connected_vertex_subset_count T.graph at hlt
  refine ⟨hb,ht,hC.1,?_,?_,he.trans_lt hlt⟩
  · change Fintype.card C.V=Fintype.card T.V
    change Fintype.card C.V+1=a+b+(t+2) at len
    change Fintype.card T.V+3=k+(a+l)+(p+m)+(q+j) at hsize
    have hb' : b=k+p+q-4 := rfl
    have ht' : t=l+m+j := rfl
    omega
  · change cut_vertex_count C.graph=cut_vertex_count T.graph
    have hc : cut_vertex_count C.graph=t+2+1 := hC.2
    change cut_vertex_count T.graph=l+m+j+3 at hcuts
    have ht' : t=l+m+j := rfl
    omega
end ThreeArm1491
end

theorem cut_three_terminal_block_paths_have_strict_admissible_competitor (k : ℕ) (hk : 3 ≤ k) (G : SimpleGraph (Fin k)) (hG : G.Connected)
    (hdel : ∀v:Fin k,(G.induce ({v}ᶜ : Set (Fin k))).Connected)
    (u v w : Fin k) (huv : u≠v) (hvw : v≠w) (huw : u≠w)
    (a p q l m j : ℕ) (ha : 2 ≤ a) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpa : p ≤ a) (hqa : q ≤ a) :
    let T := ThreeArm1491.pack G u v w (ThreeArm1491.arm a ha l) (ThreeArm1491.arm p hp m) (ThreeArm1491.arm q hq j)
    let b := k+p+q-4
    ∃hb : 2 ≤ b,
      let C := CycleCut1491.Word.graphPath a b ha hb (List.replicate (l+m+j+2) CycleCut1491.Word.bridge)
      T.graph.Connected ∧ C.graph.Connected ∧ Fintype.card C.V=Fintype.card T.V ∧
      cut_vertex_count C.graph=cut_vertex_count T.graph ∧
      connected_vertex_subset_count C.graph < connected_vertex_subset_count T.graph := by exact ThreeArm1491.admissible_star k hk G hG hdel u v w huv hvw huw a p q l m j ha hp hq hpa hqa
