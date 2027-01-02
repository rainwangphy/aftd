import AFTD.Prelude
import AFTD.Kb.Tcs.StParitySelection
import AFTD.Kb.Tcs.StLockedPathUnique
import AFTD.Kb.Tcs.StSpinFreeEnds
import AFTD.Kb.Tcs.StChainWalk
import AFTD.Kb.Tcs.StSpinBalance
import AFTD.Kb.Tcs.StSpinPack

/-!
# st_flexible_rotation

Topic: graphs   Node: 56c4fab51f5e

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

Let P be a simple path between distinct x and y in a finite graph. Let K be a subset of its vertices including both ends and a further vertex z. Let D satisfy STPin.Allowed P D. Assume every D-closed subset of K together with the exterior that avoids the ends meets K evenly. There is a simple path from x to y with a different support list containing K and using only edges of P or D.
-/

open SimpleGraph SimpleGraph.Walk STSpin

theorem st_flexible_rotation {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (K : Set V) (hk : ∀ a ∈ K, a ∈ P.support) (hx : x ∈ K) (hy : y ∈ K)
    (z : V) (hz : z ∈ K) (zx : z ≠ x) (zy : z ≠ y)
    (D : V → V → Prop) (ok : STPin.Allowed P D)
    (profile : ∀ A : Set V, A ⊆ {u | u ∉ P.support ∨ u ∈ K} → x ∉ A → y ∉ A →
      (∀ u ∈ A, ∀ v, D u v → v ∈ A) → Even (A ∩ K).ncard) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support ≠ P.support ∧
      (∀ a ∈ K, a ∈ Q.support) ∧
      ∀ ⦃u v⦄, Q.toSubgraph.Adj u v → P.toSubgraph.Adj u v ∨ D u v := by
  classical
  let F := {u | u ∈ P.support ∧ (u = x ∨ u = y ∨ u ∉ K)}
  have cut : ∀ A : Set V, Disjoint A F → (∀ u ∈ A, ∀ v, D u v → v ∈ A) → Even (A ∩ K).ncard := by
    intro A dis cl
    have free := Set.disjoint_left.mp dis
    refine profile A ?_ (fun h => free h ⟨hk x hx, Or.inl rfl⟩)
      (fun h => free h ⟨hk y hy, Or.inr (Or.inl rfl)⟩) cl
    intro u hu
    by_cases mem : u ∈ K
    · exact Or.inr mem
    · exact Or.inl (fun hp' => free hu ⟨hp', Or.inr (Or.inr mem)⟩)
  obtain ⟨R,rs,sub,deg⟩ := st_parity_selection D ok.1 F K cut
  let S := {u | u = x ∨ u = y ∨ Odd {v | R u v}.ncard}
  have inc : K ⊆ S := by
    intro u hu
    by_cases ux : u = x
    · exact Or.inl ux
    by_cases uy : u = y
    · exact Or.inr (Or.inl uy)
    have nf : u ∉ F := fun h => h.2.elim ux (fun h' => h'.elim uy (fun h'' => h'' hu))
    exact Or.inr (Or.inr (ZMod.natCast_eq_one_iff_odd.mp ((deg u nf).trans (bit_true hu))))
  have stay : ∀ u ∈ S, u ∈ P.support := by
    rintro u (rfl|rfl|h)
    · exact hk _ hx
    · exact hk _ hy
    by_contra bad
    have e := deg u (fun h => bad h.1)
    rw [h.natCast_zmod_two,bit_false (show u ∉ K from fun h => bad (hk u h))] at e
    exact one_ne_zero e
  let H := fun u v => P.toSubgraph.Adj u v ∨ R u v
  have inG : ∀ ⦃u v⦄, H u v → G.Adj u v :=
    fun _ _ h => h.elim (fun h => P.toSubgraph.adj_sub h) (fun h => (ok.2.1 (sub h)).1)
  have hs : ∀ ⦃u v⦄, H u v → H v u :=
    fun _ _ h => h.imp (fun h => h.symm) (fun h => rs h)
  have hi' : ∀ u, ¬ H u u := fun _ h => (inG h).ne rfl
  have apart : ¬ H x y := by
    rintro (h|h)
    · obtain ⟨i,ei,il⟩ := mem_support_iff_exists_getVert.mp (hk z hz)
      have ii : i ≠ 0 := fun e => zx (ei.symm.trans ((hp.getVert_eq_start_iff il).mpr e))
      have ie : i ≠ P.length := fun e => zy (ei.symm.trans ((hp.getVert_eq_end_iff il).mpr e))
      have e : P.getVert 1 = y := hp.snd_of_toSubgraph_adj h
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
    have zero : ((P.toSubgraph.neighborSet u).ncard : ZMod 2) = 0 := by
      by_cases hu : u ∈ P.support
      · obtain ⟨i,rfl,hlt⟩ := mem_support_iff_exists_getVert.mp hu
        have i0 : i ≠ 0 := by rintro rfl; exact ux P.getVert_zero
        have il : i < P.length := by
          have he : i ≠ P.length := by rintro rfl; exact uy P.getVert_length
          omega
        rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two i0 il]
        decide
      · have em : P.toSubgraph.neighborSet u = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ h => hu (mem_support_of_adj_toSubgraph h)
        rw [em,Set.ncard_empty,Nat.cast_zero]
    change (((P.toSubgraph.neighborSet u ∪ {v | R u v}).ncard : ℕ) : ZMod 2) = _
    rw [Set.ncard_union_eq hd, Nat.cast_add,zero,zero_add]
    by_cases hu : Odd {v | R u v}.ncard
    · exact hu.natCast_zmod_two.trans (bit_true (show u ∈ S from Or.inr (Or.inr hu))).symm
    · have n : u ∉ S := fun h => h.elim ux (fun h' => h'.elim uy hu)
      exact (Nat.not_odd_iff_even.mp hu).natCast_zmod_two.trans (bit_false n).symm
  have p : STSpin.Path H S y P.support := by
    refine ⟨hp.support_nodup,?_,?_,stay⟩
    · exact (STPin.chain P).imp (fun {_ _} h => Or.inl h)
    · rw [List.getLast?_eq_some_getLast P.support_ne_nil,P.getLast_support]
  have head : P.support.headD y = x := by cases P <;> rfl
  obtain ⟨l,⟨nd,ch,last,cov⟩,hd,ne⟩ := st_spin_free_ends H hs hi' S y x xy.symm
    (inc hy) (inc hx) apart z (inc hz) zy zx par P.support p head
  obtain ⟨Q,hq,eq,adj⟩ := st_chain_walk l nd hd last H hs inG ch
  refine ⟨Q,hq,fun h => ne (eq.symm.trans h),?_,?_⟩
  · rw [eq]
    exact fun u hu => cov _ (inc hu)
  · intro u v h
    exact (adj h).imp_right (fun h' => sub h')
