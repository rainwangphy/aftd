import AFTD.Prelude
import AFTD.Kb.Tcs.RootedExteriorChain
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutThreeTerminalCoreWithBridgedGadgets
import AFTD.Kb.Tcs.CutThreeTerminalBlockPathsHaveStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.GlueVertexCardAddOne
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.CutEndGadget

/-!
# rooted_exterior_chain_admissible

Topic: graphs   Node: 8e4b9ccfda7b

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

Every rooted graph R selected by rooted_exterior_chain a l is connected, has a+l vertices and has exactly l cut vertices different from its root. The root itself can be a cut vertex.
-/

open CycleCut1491 CycleCut1491.Word in
theorem rooted_exterior_chain_admissible (a l : ℕ) (R : CycleCut1491.Word.RootedGraph)
    (h : rooted_exterior_chain a l R) :
    R.graph.Connected ∧ Fintype.card R.V = a+l ∧ CycleCut1491.Word.away R = l := by
  rcases h with ⟨ha, rfl⟩ | ⟨b,hb,hc,_,rfl⟩ | ⟨hl,k,hk,hd,_,rfl⟩
  · obtain ⟨v,w,n⟩ := ThreeArm1491.arm_shape a l ha
    exact ⟨v.1,n,w⟩
  · let P := ThreeArm1491.arm (a+1-b) hc l
    obtain ⟨v,w,n⟩ := ThreeArm1491.arm_shape (a+1-b) l hc
    change valid P at v
    change away P = l at w
    change Fintype.card P.V = a+1-b+l at n
    have good := end_good b hb
    let z : Fin b := ⟨0,by omega⟩
    have nontr : ∃ t : Fin b, t ≠ z :=
      ⟨⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; change 1=0 at this; omega⟩
    have cuts_eq := glued_cuts P.graph (cut_end_gadget b hb) P.root z v.1 good.1 v.2 nontr good.2
    refine ⟨join_conn _ _ _ _ v.1 good.1,?_,?_⟩
    · have he := glue_vertex_card_add_one (V:=P.V) z
      change Fintype.card (close P b hb).V + 1 = Fintype.card P.V + Fintype.card (Fin b) at he
      rw [Fintype.card_fin] at he
      change Fintype.card (close P b hb).V = a+l
      omega
    · change ((cuts (graph_glue_at_root P.graph (cut_end_gadget b hb) P.root z)).erase
        (Sum.inl P.root)).card = l
      rw [cuts_eq,Finset.card_erase_of_mem (by
        exact Finset.mem_map.mpr ⟨P.root,Finset.mem_insert_self _ _,rfl⟩),
        Finset.card_map,Finset.card_insert_of_notMem (Finset.notMem_erase _ _),Nat.add_sub_cancel]
      exact w
  · let P := ThreeArm1491.arm (a+2-k) hd (l-1)
    let B : Block := ⟨k, by omega⟩
    obtain ⟨v,w,n⟩ := ThreeArm1491.arm_shape (a+2-k) (l-1) hd
    have y := step_valid P v B
    change Fintype.card P.V = a+2-k+(l-1) at n
    have he := glue_vertex_card_add_one (V:=P.V) (⟨0,by omega⟩ : Fin k)
    change Fintype.card (extend P B).V + 1 = Fintype.card P.V + Fintype.card (Fin k) at he
    rw [Fintype.card_fin] at he
    change away P = l-1 at w
    refine ⟨y.1.1,?_,y.2.trans (by omega)⟩
    change Fintype.card (extend P B).V = a+l
    omega
