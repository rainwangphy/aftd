import AFTD.Prelude
import AFTD.Kb.Tcs.StSpinFreeEnds
import AFTD.Kb.Tcs.StSpineUnique
import AFTD.Kb.Tcs.StSpinBalance
import AFTD.Kb.Tcs.StSpinPack

/-!
# st_even_incidence_gain

Topic: graphs   Node: 8b0408e85ba1

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4.

Let P be an induced path of length at least two between distinct endpoints in a finite graph. If some symmetric selection of edges joining the path to the exterior has odd degree at each internal path vertex and even degree at each exterior vertex, there is a strictly longer simple path with the same endpoints containing every vertex of P.
-/

open SimpleGraph SimpleGraph.Walk STSpin

namespace STSpin

private theorem lengthen {V : Type*} {G : SimpleGraph V} {x y : V}
    (P : G.Walk x y) (hp : P.IsPath)
    (hi : ∀ u ∈ P.support, ∀ v ∈ P.support, G.Adj u v → P.toSubgraph.Adj u v)
    (l : List V) (nd : l.Nodup) (ch : l.IsChain G.Adj)
    (head : l.headD y = x) (last : l.getLast? = some y)
    (cov : ∀ u ∈ P.support, u ∈ l) (ne : l ≠ P.support) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length ∧ ∀ u ∈ P.support, u ∈ Q.support := by
  classical
  have nl : l ≠ [] := by rintro rfl; simp at last
  have hx : l.head nl = x := by cases l <;> first | exact head | contradiction
  have hy : l.getLast nl = y := by rwa [List.getLast?_eq_some_getLast nl,Option.some_inj] at last
  have strict : P.support.toFinset ⊂ l.toFinset := by
    refine ⟨fun u hu => List.mem_toFinset.mpr (cov u (List.mem_toFinset.mp hu)), ?_⟩
    intro sub
    have incl (u : V) (h : u ∈ l) : u ∈ P.support :=
      List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h))
    have c := ch.imp_of_mem_imp (fun a b ha hb => hi a (incl a ha) b (incl b hb))
    exact ne (st_spine_unique P hp l nd c (by rw [List.head?_eq_some_head nl,hx]) last)
  let Q := (Walk.ofSupport l nl ch).copy hx hy
  have eq : Q.support = l := by simp [Q]
  refine ⟨Q,Q.isPath_def.mpr (eq.symm ▸ nd),?_,by rwa [eq]⟩
  have h := Finset.card_lt_card strict
  rw [List.toFinset_card_of_nodup hp.support_nodup, List.toFinset_card_of_nodup nd,
    ← eq, length_support, length_support] at h
  exact Nat.lt_of_succ_lt_succ h

end STSpin

theorem st_even_incidence_gain {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (hi : ∀ u ∈ P.support, ∀ v ∈ P.support, G.Adj u v → P.toSubgraph.Adj u v)
    (long : 2 ≤ P.length)
    (R : V → V → Prop) (sym : ∀ ⦃u v⦄, R u v → R v u)
    (edge : ∀ ⦃u v⦄, R u v → G.Adj u v)
    (cross : ∀ ⦃u v⦄, R u v → (u ∈ P.support ↔ v ∉ P.support))
    (odd : ∀ u ∈ P.support, u ≠ x → u ≠ y → Odd {v | R u v}.ncard)
    (even : ∀ u ∉ P.support, Even {v | R u v}.ncard) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length ∧ ∀ u ∈ P.support, u ∈ Q.support := by
  classical
  let S := {u | u ∈ P.support}
  let H := fun u v => P.toSubgraph.Adj u v ∨ R u v
  have sub : ∀ ⦃u v⦄, H u v → G.Adj u v :=
    fun _ _ h => h.elim (fun h => P.toSubgraph.adj_sub h) (fun h => edge h)
  have hs : ∀ ⦃u v⦄, H u v → H v u :=
    fun _ _ h => h.imp (fun h => h.symm) (fun h => sym h)
  have hi' : ∀ u, ¬ H u u := fun _ h => (sub h).ne rfl
  have apart : ¬ H x y := by
    rintro (h|h)
    · have e : P.getVert 1 = y := hp.snd_of_toSubgraph_adj h
      have := (hp.getVert_eq_end_iff (by omega : 1 ≤ P.length)).mp e
      omega
    · exact (cross h).mp P.start_mem_support P.end_mem_support
  have par : ∀ u, u ≠ y → u ≠ x → ({v | H u v}.ncard : ZMod 2) = STSpin.bit (u ∈ S) := by
    intro u uy ux
    have hd : Disjoint (P.toSubgraph.neighborSet u) {v | R u v} := by
      rw [Set.disjoint_left]
      intro v hv hr
      change P.toSubgraph.Adj u v at hv
      exact ((cross hr).mp (mem_support_of_adj_toSubgraph hv)) (mem_support_of_adj_toSubgraph hv.symm)
    change (((P.toSubgraph.neighborSet u ∪ {v | R u v}).ncard : ℕ) : ZMod 2) = _
    rw [Set.ncard_union_eq hd, Nat.cast_add]
    by_cases hu : u ∈ P.support
    · rw [(odd u hu ux uy).natCast_zmod_two,bit_true (show u ∈ S from hu)]
      obtain ⟨i,rfl,hlt⟩ := mem_support_iff_exists_getVert.mp hu
      have i0 : i ≠ 0 := by rintro rfl; exact ux P.getVert_zero
      have il : i < P.length := by
        have he : i ≠ P.length := by rintro rfl; exact uy P.getVert_length
        omega
      rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two i0 il]
      decide
    · have em : P.toSubgraph.neighborSet u = ∅ := by
        exact Set.eq_empty_iff_forall_notMem.mpr fun _ h => hu (mem_support_of_adj_toSubgraph h)
      rw [em,Set.ncard_empty,Nat.cast_zero,zero_add,(even u hu).natCast_zmod_two,
        bit_false (show u ∉ S from hu)]
  have p : STSpin.Path H S y P.support := by
    refine ⟨hp.support_nodup,?_,?_,fun _ h => h⟩
    · exact P.isChain_adj_support.imp_of_mem_imp (fun u v hu hv h => Or.inl (hi u hu v hv h))
    · rw [List.getLast?_eq_some_getLast P.support_ne_nil,P.getLast_support]
  have head : P.support.headD y = x := by cases P <;> rfl
  obtain ⟨l,⟨nd,ch,last,cov⟩,hd,ne⟩ := st_spin_free_ends H hs hi' S y x xy.symm
    P.end_mem_support P.start_mem_support apart (P.getVert 1) (P.getVert_mem_support 1)
    (mt (hp.getVert_eq_end_iff (by omega : 1 ≤ P.length)).mp (by omega))
    (mt (hp.getVert_eq_start_iff (by omega : 1 ≤ P.length)).mp (by omega)) par P.support p head
  exact STSpin.lengthen P hp hi l nd (ch.imp sub) hd last cov ne
