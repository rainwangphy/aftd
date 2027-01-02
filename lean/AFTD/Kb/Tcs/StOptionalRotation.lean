import AFTD.Prelude
import AFTD.Kb.Tcs.StParitySelection
import AFTD.Kb.Tcs.StSpinFreeEnds
import AFTD.Kb.Tcs.StChainWalk
import AFTD.Kb.Tcs.StSpinBalance
import AFTD.Kb.Tcs.StSpinPack

/-!
# st_optional_rotation

Topic: graphs   Node: 9475d5327d7e

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

Let K contain both ends and another vertex of a finite induced path P. Let D be an allowed set of incidences to exterior vertices. Suppose any subset of K avoiding the ends and closed in the full spine under sharing a D-neighbor has even size. Then there is a different path between the same ends visiting every vertex of K, with exterior contacts to K in D.
-/

open SimpleGraph SimpleGraph.Walk STSpin

namespace STSpin

def Profile {V : Type*} {G : SimpleGraph V} {x y : V} (P : G.Walk x y)
    (K : Set V) (D : V → V → Prop) : Prop :=
  ∀ A ⊆ K, x ∉ A → y ∉ A →
    (∀ a ∈ A, ∀ t ∉ P.support, D a t → ∀ b ∈ P.support, D t b → b ∈ A) →
    Even A.ncard

end STSpin

theorem st_optional_rotation {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (hi : ∀ u ∈ P.support, ∀ v ∈ P.support, G.Adj u v → P.toSubgraph.Adj u v)
    (K : Set V) (hk : ∀ a ∈ K, a ∈ P.support) (hx : x ∈ K) (hy : y ∈ K)
    (z : V) (hz : z ∈ K) (zx : z ≠ x) (zy : z ≠ y)
    (D : V → V → Prop) (sym : ∀ ⦃u v⦄, D u v → D v u)
    (edge : ∀ ⦃u v⦄, D u v → G.Adj u v)
    (cross : ∀ ⦃u v⦄, D u v → (u ∈ P.support ↔ v ∉ P.support))
    (profile : STSpin.Profile P K D) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support ≠ P.support ∧
      (∀ a ∈ K, a ∈ Q.support) ∧
      ∀ t ∉ P.support, ∀ a ∈ K, Q.toSubgraph.Adj t a → D t a := by
  classical
  let F := {u | u ∈ P.support ∧ (u = x ∨ u = y ∨ u ∉ K)}
  have cut : ∀ A : Set V, Disjoint A F → (∀ u ∈ A, ∀ v, D u v → v ∈ A) → Even (A ∩ K).ncard := by
    intro A dis cl
    have free := Set.disjoint_left.mp dis
    refine profile _ (fun _ h => h.2)
      (fun h => free h.1 ⟨hk x hx,Or.inl rfl⟩)
      (fun h => free h.1 ⟨hk y hy,Or.inr (Or.inl rfl)⟩) ?_
    intro a ha t _ hat b hb htb
    have h := cl t (cl a ha.1 t hat) b htb
    exact ⟨h,by by_contra hbad; exact free h ⟨hb,Or.inr (Or.inr hbad)⟩⟩
  obtain ⟨R,rs,sub,deg⟩ := st_parity_selection D sym F K cut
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
    fun _ _ h => h.elim (fun h => P.toSubgraph.adj_sub h) (fun h => edge (sub h))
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
    · exact (cross (sub h)).mp P.start_mem_support P.end_mem_support
  have par : ∀ u, u ≠ y → u ≠ x → ({v | H u v}.ncard : ZMod 2) = STSpin.bit (u ∈ S) := by
    intro u uy ux
    have hd : Disjoint (P.toSubgraph.neighborSet u) {v | R u v} := by
      rw [Set.disjoint_left]
      intro v hv hr
      change P.toSubgraph.Adj u v at hv
      exact ((cross (sub hr)).mp (mem_support_of_adj_toSubgraph hv)) (mem_support_of_adj_toSubgraph hv.symm)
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
    · exact P.isChain_adj_support.imp_of_mem_imp (fun u v hu hv h => Or.inl (hi u hu v hv h))
    · rw [List.getLast?_eq_some_getLast P.support_ne_nil,P.getLast_support]
  have head : P.support.headD y = x := by cases P <;> rfl
  obtain ⟨l,⟨nd,ch,last,cov⟩,hd,ne⟩ := st_spin_free_ends H hs hi' S y x xy.symm
    (inc hy) (inc hx) apart z (inc hz) zy zx par P.support p head
  obtain ⟨Q,hq,eq,adj⟩ := st_chain_walk l nd hd last H hs inG ch
  refine ⟨Q,hq,fun h => ne (eq.symm.trans h),?_,?_⟩
  · rw [eq]
    exact fun u hu => cov _ (inc hu)
  · intro t ht a _ h
    exact sub ((adj h).resolve_left (fun h' => ht (mem_support_of_adj_toSubgraph h')))
