import AFTD.Prelude
import AFTD.Kb.Tcs.StParitySelection
import AFTD.Kb.Tcs.StSpinFreeEnds
import AFTD.Kb.Tcs.StChainWalk
import AFTD.Kb.Tcs.StLockedPathUnique
import AFTD.Kb.Tcs.StSpinBalance
import AFTD.Kb.Tcs.StSpinPack

/-!
# st_locked_component_gain

Topic: graphs   Node: b2dc7be66e14

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

Let P be a simple path with at least two edges between distinct x and y in a finite graph. Let D satisfy STPin.Allowed P D, meaning a symmetric relation on additional graph edges excluding xy where every chord has one endpoint whose path neighbors have no chord in D. Suppose each D-closed vertex set avoiding x,y meets the path in an even number of vertices. There is a strictly longer simple path from x to y containing every vertex of P.
-/

open SimpleGraph SimpleGraph.Walk STSpin

theorem st_locked_component_gain {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath) (long : 2 ≤ P.length)
    (D : V → V → Prop) (ok : STPin.Allowed P D)
    (cut : ∀ A : Set V, x ∉ A → y ∉ A → (∀ u ∈ A, ∀ v, D u v → v ∈ A) →
      Even {u | u ∈ A ∧ u ∈ P.support}.ncard) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length ∧ ∀ a ∈ P.support, a ∈ Q.support := by
  classical
  obtain ⟨R,sym,sub,deg⟩ := st_parity_selection D ok.1 {x,y} {u | u ∈ P.support}
    (fun A h => cut A (fun hx => Set.disjoint_left.mp h hx (by simp))
      (fun hy => Set.disjoint_left.mp h hy (by simp)))
  let S := {u | u ∈ P.support}
  let H := fun u v => P.toSubgraph.Adj u v ∨ R u v
  have subG : ∀ ⦃u v⦄, H u v → G.Adj u v :=
    fun _ _ h => h.elim (fun h => P.toSubgraph.adj_sub h) (fun h => (ok.2.1 (sub h)).1)
  have hs : ∀ ⦃u v⦄, H u v → H v u :=
    fun _ _ h => h.imp (fun h => h.symm) (fun h => sym h)
  have hi' : ∀ u, ¬ H u u := fun _ h => (subG h).ne rfl
  have apart : ¬ H x y := by
    rintro (h|h)
    · have e : P.getVert 1 = y := hp.snd_of_toSubgraph_adj h
      have := (hp.getVert_eq_end_iff (by omega : 1 ≤ P.length)).mp e
      omega
    · exact ok.2.2.1 (sub h)
  have par : ∀ u, u ≠ y → u ≠ x → ({v | H u v}.ncard : ZMod 2) = STSpin.bit (u ∈ S) := by
    intro u uy ux
    have hd : Disjoint (P.toSubgraph.neighborSet u) {v | R u v} := by
      rw [Set.disjoint_left]
      intro v hv hr
      change P.toSubgraph.Adj u v at hv
      exact (ok.2.1 (sub hr)).2 hv
    change (((P.toSubgraph.neighborSet u ∪ {v | R u v}).ncard : ℕ) : ZMod 2) = _
    rw [Set.ncard_union_eq hd, Nat.cast_add]
    by_cases hu : u ∈ P.support
    · have hu' : u ∉ ({x,y} : Set V) := by simp [ux,uy]
      rw [deg u hu',bit_true (show u ∈ S from hu)]
      obtain ⟨i,rfl,hlt⟩ := mem_support_iff_exists_getVert.mp hu
      have i0 : i ≠ 0 := by rintro rfl; exact ux P.getVert_zero
      have il : i < P.length := by
        have he : i ≠ P.length := by rintro rfl; exact uy P.getVert_length
        omega
      rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two i0 il]
      decide
    · have em : P.toSubgraph.neighborSet u = ∅ := by
        exact Set.eq_empty_iff_forall_notMem.mpr fun _ h => hu (mem_support_of_adj_toSubgraph h)
      rw [em,Set.ncard_empty,Nat.cast_zero,zero_add,deg u (by simp [ux,uy])]
  have p : STSpin.Path H S y P.support := by
    refine ⟨hp.support_nodup,?_,?_,fun _ h => h⟩
    · exact (STPin.chain P).imp (fun {_ _} h => Or.inl h)
    · rw [List.getLast?_eq_some_getLast P.support_ne_nil,P.getLast_support]
  have head : P.support.headD y = x := by cases P <;> rfl
  obtain ⟨l,⟨nd,ch,last,cov⟩,hd,ne⟩ := st_spin_free_ends H hs hi' S y x xy.symm
    P.end_mem_support P.start_mem_support apart (P.getVert 1) (P.getVert_mem_support 1)
    (mt (hp.getVert_eq_end_iff (by omega : 1 ≤ P.length)).mp (by omega))
    (mt (hp.getVert_eq_start_iff (by omega : 1 ≤ P.length)).mp (by omega)) par P.support p head
  obtain ⟨Q,hq,e,adj⟩ := st_chain_walk l nd hd last H hs subG ch
  have cover : ∀ a ∈ P.support, a ∈ Q.support := by rw [e]; exact cov
  refine ⟨Q,hq,lt_of_not_ge ?_,cover⟩
  intro short
  apply ne
  exact e.symm.trans (st_locked_path_unique xy P hp D ok Q hq cover
    (fun {_ _} h => (adj h).imp_right (fun h' => sub h')) short)
