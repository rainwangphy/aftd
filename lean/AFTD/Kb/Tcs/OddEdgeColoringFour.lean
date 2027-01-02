import AFTD.Prelude
import AFTD.Kb.Tcs.OddEdgeForestTwo
import AFTD.Kb.Tcs.OddEdgeEvenCore

/-!
# odd_edge_coloring_four

Topic: graphs   Node: 9468bfed6196

Provenance: formalization of a published result. Source: Submitted by @jowicoff, GH-8. Strong odd colorings of planar graphs with at most 192 colors, v1.0, 2026-12-29, https://joshuawicoff.com/strong-odd-planar/StrongOdd-Planar-192-v1.0.pdf, §4, citing [6] Proposition 1.4 and arXiv:2406.10192v2 Theorem 1.1, first assertion. See https://korandi.org/docs/misc/setsgraphsnumbers/setsgraphsnumbers41.pdf#page=4 .

For every finite simple graph H there is an assignment of four colors to unordered pairs of vertices such that for every vertex v and color j the number of neighbors w whose edge {v,w} has color j is zero or odd. Only colors on edges matter, and the edge coloring need not be proper.
-/

open Finset in
theorem odd_edge_star {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    ∃ a : Sym2 V → Bool, (∀ v, ((G.neighborFinset v).filter fun w => a s(v,w) = true) = ∅ ∨
      Odd ((G.neighborFinset v).filter fun w => a s(v,w) = true).card) ∧
      (∀ e, a e = true → r ∈ e) ∧
      (∀ w u, G.Adj r w → G.Adj r u → a s(r,w) = false → a s(r,u) = false → w = u) := by
  classical
  let N := G.neighborFinset r
  have h : ∃ k : V, N.erase k = ∅ ∨ Odd (N.erase k).card := by
    by_cases hn : N = ∅
    · exact ⟨r,Or.inl (by simp [hn])⟩
    by_cases ho : Odd N.card
    · have nr : r ∉ N := by simp [N]
      exact ⟨r,Or.inr (by rwa [erase_eq_of_notMem nr])⟩
    obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr hn
    refine ⟨k,Or.inr ?_⟩
    rw [card_erase_of_mem hk,Nat.odd_iff]
    rw [Nat.odd_iff] at ho
    have := card_pos.mpr (show N.Nonempty from ⟨k,hk⟩)
    omega
  obtain ⟨k,hk⟩ := h
  let a (e : Sym2 V) : Bool := decide (r ∈ e ∧ e ≠ s(r,k))
  have pick (w : V) : a s(r,w) = true ↔ w ≠ k := by
    simp only [a,decide_eq_true_eq,Sym2.mem_mk_left,true_and]
    exact not_congr (Sym2.mkEmbedding r).injective.eq_iff
  have touch (e : Sym2 V) (he : a e = true) : r ∈ e := by
    simp only [a,decide_eq_true_eq] at he
    exact he.1
  refine ⟨a,?_,touch,?_⟩
  · intro v
    by_cases hv : v = r
    · subst v
      have eq : ((G.neighborFinset r).filter fun w => a s(r,w) = true) = N.erase k := by
        ext w
        simp only [mem_filter,pick,N,mem_erase,and_comm]
      rwa [eq]
    let A := (G.neighborFinset v).filter fun w => a s(v,w) = true
    have sub : A ⊆ {r} := by
      intro w hw
      have mem := touch _ (mem_filter.mp hw).2
      exact mem_singleton.mpr ((Sym2.mem_iff.mp mem).resolve_left (Ne.symm hv)).symm
    have le := card_le_card sub
    rw [card_singleton] at le
    change A = ∅ ∨ Odd A.card
    rw [← card_eq_zero,Nat.odd_iff]
    omega
  intro w u _ _ hw hu
  have eq (x : V) (hx : a s(r,x) = false) : x = k :=
    Classical.byContradiction fun ne => Bool.false_ne_true (hx.symm.trans ((pick x).mpr ne))
  exact (eq w hw).trans (eq u hu).symm

open Finset in
theorem odd_edge_two_and_forest {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f a : Sym2 V → Bool) (d : V → ℕ)
    (first : ∀ v, ((G.neighborFinset v).filter fun w => f s(v,w) = true) = ∅ ∨
      Odd ((G.neighborFinset v).filter fun w => f s(v,w) = true).card)
    (second : ∀ v, ((G.neighborFinset v).filter fun w => a s(v,w) = true) = ∅ ∨
      Odd ((G.neighborFinset v).filter fun w => a s(v,w) = true).card)
    (dis : ∀ e, f e = true → a e = false)
    (ne : ∀ v w, G.Adj v w → f s(v,w) = false → a s(v,w) = false → d v ≠ d w)
    (uniq : ∀ v w u, G.Adj v w → G.Adj v u →
      f s(v,w) = false → f s(v,u) = false → a s(v,w) = false → a s(v,u) = false →
      d w < d v → d u < d v → w = u) :
    ∃ g : Sym2 V → Fin 4, ∀ v, ∀ j : Fin 4,
      ((G.neighborFinset v).filter fun w => g s(v,w) = j) = ∅ ∨
      Odd ((G.neighborFinset v).filter fun w => g s(v,w) = j).card := by
  classical
  let R : SimpleGraph V := G ⊓ SimpleGraph.fromEdgeSet {e | f e = false ∧ a e = false}
  have mem (v w : V) : R.Adj v w ↔ G.Adj v w ∧ f s(v,w) = false ∧ a s(v,w) = false :=
    ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,h.1.ne⟩⟩
  obtain ⟨b,hb⟩ := odd_edge_forest_two R d
    (fun v w h => ne v w h.1 h.2.1.1 h.2.1.2)
    (fun v w u hw hu => uniq v w u hw.1 hu.1 hw.2.1.1 hu.2.1.1 hw.2.1.2 hu.2.1.2)
  let t (c : Bool) : Fin 4 := if c then 3 else 2
  let g (e : Sym2 V) : Fin 4 := if f e then 0 else if a e then 1 else t (b e)
  refine ⟨g,?_⟩
  intro v j
  have rest (c : Bool) :
      ((G.neighborFinset v).filter fun w => g s(v,w) = t c) = ∅ ∨
      Odd ((G.neighborFinset v).filter fun w => g s(v,w) = t c).card := by
    have eq : ((G.neighborFinset v).filter fun w => g s(v,w) = t c) =
        ((R.neighborFinset v).filter fun w => b s(v,w) = c) := by
      ext w
      simp only [mem_filter,SimpleGraph.mem_neighborFinset,mem]
      cases c <;> cases ef : f s(v,w) <;> cases ea : a s(v,w) <;> cases eb : b s(v,w) <;>
        simp [g,ef,ea,eb,t]
    rw [eq]
    exact hb v c
  fin_cases j
  · have eq : ((G.neighborFinset v).filter fun w => g s(v,w) = 0) =
        ((G.neighborFinset v).filter fun w => f s(v,w) = true) := by
      apply filter_congr
      intro w _
      cases ef : f s(v,w) <;> cases ea : a s(v,w) <;> cases eb : b s(v,w) <;>
        simp [g,ef,ea,eb,t]
    exact (show
      ((G.neighborFinset v).filter fun w => g s(v,w) = 0) = ∅ ∨
        Odd ((G.neighborFinset v).filter fun w => g s(v,w) = 0).card from by
        rw [eq]
        exact first v)
  · have eq : ((G.neighborFinset v).filter fun w => g s(v,w) = 1) =
        ((G.neighborFinset v).filter fun w => a s(v,w) = true) := by
      apply filter_congr
      intro w _
      cases ef : f s(v,w) with
      | true => simp [g,ef,dis _ ef]
      | false => cases ea : a s(v,w) <;> cases eb : b s(v,w) <;> simp [g,ef,ea,eb,t]
    exact (show ((G.neighborFinset v).filter fun w => g s(v,w) = 1) = ∅ ∨
      Odd ((G.neighborFinset v).filter fun w => g s(v,w) = 1).card from by
        rw [eq]
        exact second v)
  · exact rest false
  exact rest true

open Finset in
theorem odd_edge_restore_vertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (S : Set V) (hs : ∀ v, v ∈ S ↔ v ≠ r)
    [Fintype S] [DecidableRel (G.induce S).Adj]
    (f : Sym2 S → Bool) (d : S → ℕ)
    (first : ∀ v, Odd (((G.induce S).neighborFinset v).filter fun w => f s(v,w) = true).card)
    (ne : ∀ v w, (G.induce S).Adj v w → f s(v,w) = false → d v ≠ d w)
    (uniq : ∀ v w u, (G.induce S).Adj v w → (G.induce S).Adj v u →
      f s(v,w) = false → f s(v,u) = false → d w < d v → d u < d v → w = u) :
    ∃ g : Sym2 V → Fin 4, ∀ v, ∀ j : Fin 4,
      ((G.neighborFinset v).filter fun w => g s(v,w) = j) = ∅ ∨
      Odd ((G.neighborFinset v).filter fun w => g s(v,w) = j).card := by
  classical
  let inc : Sym2 S → Sym2 V := Sym2.map Subtype.val
  have inj : Function.Injective inc := Sym2.map.injective Subtype.val_injective
  let F := Function.extend inc f (fun _ => false)
  have eq (v w : S) : F s(v.val,w.val) = f s(v,w) := inj.extend_apply f _ s(v,w)
  have out (e : Sym2 V) (h : r ∈ e) : F e = false := by
    apply Function.extend_apply'
    rintro ⟨x,rfl⟩
    obtain ⟨u,_,hu⟩ := Sym2.mem_map.mp h
    exact (hs _).mp u.property hu
  let D (v : V) := if h : v ∈ S then d ⟨v,h⟩ else univ.sup d + 1
  have same (v : S) : D v.val = d v := by simp [D,v.property]
  have high (v : V) (hv : v ≠ r) : D v < D r := by
    let x : S := ⟨v,(hs v).mpr hv⟩
    have nr : r ∉ S := by simp [hs]
    have hr : D r = univ.sup d + 1 := dif_neg nr
    rw [hr,show D v = d x from same x]
    exact Nat.lt_succ_of_le (le_sup (f := d) (mem_univ x))
  obtain ⟨a,star,touch,one⟩ := odd_edge_star G r
  refine odd_edge_two_and_forest G F a D ?first star ?_ ?_ ?_
  rotate_left
  · intro e he
    cases ha : a e
    · rfl
    exact False.elim (Bool.false_ne_true ((out e (touch e ha)).symm.trans he))
  · intro v w adj hf _
    by_cases vr : v = r
    · subst v
      exact (high w adj.ne.symm).ne'
    by_cases wr : w = r
    · subst w
      exact (high v adj.ne).ne
    let x : S := ⟨v,(hs v).mpr vr⟩
    let y : S := ⟨w,(hs w).mpr wr⟩
    rw [show D v = d x from same x,show D w = d y from same y]
    exact ne x y adj ((eq x y).symm.trans hf)
  · intro v w u av aw fw fu aw' au' lw lu
    by_cases vr : v = r
    · subst v
      exact one w u av aw aw' au'
    have lower (t : V) (lt : D t < D v) : t ≠ r := fun h => by
      subst t
      exact (high v vr).not_gt lt
    let x : S := ⟨v,(hs v).mpr vr⟩
    let y : S := ⟨w,(hs w).mpr (lower w lw)⟩
    let z : S := ⟨u,(hs u).mpr (lower u lu)⟩
    rw [show D v = d x from same x,show D w = d y from same y] at lw
    rw [show D v = d x from same x,show D u = d z from same z] at lu
    exact congrArg Subtype.val (uniq x y z av aw ((eq x y).symm.trans fw)
      ((eq x z).symm.trans fu) lw lu)
  intro v
  by_cases vr : v = r
  · subst v
    left
    apply eq_empty_of_forall_notMem
    intro w hw
    exact Bool.false_ne_true ((out _ (Sym2.mem_mk_left r w)).symm.trans (mem_filter.mp hw).2)
  right
  let x : S := ⟨v,(hs v).mpr vr⟩
  have card : (((G.induce S).neighborFinset x).filter fun w => f s(x,w) = true).card =
      ((G.neighborFinset v).filter fun w => F s(v,w) = true).card := by
    refine card_bij (fun w _ => w.val) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hm,he⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(G.mem_neighborFinset v w.val).mpr
        (((G.induce S).mem_neighborFinset x w).mp hm),(eq x w).trans he⟩
    · intro u _ w _ h
      exact Subtype.ext h
    intro w hw
    obtain ⟨hm,he⟩ := mem_filter.mp hw
    have wr : w ≠ r := by
      rintro rfl
      exact Bool.false_ne_true ((out _ (Sym2.mem_mk_right _ _)).symm.trans he)
    let y : S := ⟨w,(hs w).mpr wr⟩
    exact ⟨y,mem_filter.mpr ⟨((G.induce S).mem_neighborFinset x y).mpr
      ((G.mem_neighborFinset v w).mp hm),(eq x y).symm.trans he⟩,rfl⟩
  rw [← card]
  exact first x

theorem odd_edge_connected_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected) :
    ∃ g : Sym2 V → Fin 4, ∀ v, ∀ j : Fin 4,
      ((G.neighborFinset v).filter fun w => g s(v,w) = j) = ∅ ∨
      Odd ((G.neighborFinset v).filter fun w => g s(v,w) = j).card := by
  classical
  by_cases even : Even (Fintype.card V)
  · obtain ⟨f,d,odd,ne,uniq⟩ := odd_edge_even_core G conn even
    exact odd_edge_two_and_forest G f (fun _ => false) d (fun v => Or.inr (odd v))
      (fun _ => Or.inl (by simp)) (fun _ _ => rfl)
      (fun v w h t _ => ne v w h t)
      (fun v w u h j ew eu _ _ => uniq v w u h j ew eu)
  rcases subsingleton_or_nontrivial V with small|big
  · refine ⟨fun _ => 0,fun v _ => Or.inl ?_⟩
    apply Finset.eq_empty_of_forall_notMem
    intro w hw
    exact ((G.mem_neighborFinset v w).mp (Finset.mem_filter.mp hw).1).ne (Subsingleton.elim _ _)
  obtain ⟨r,c⟩ := conn.exists_connected_induce_compl_singleton_of_finite_nontrivial
  have h : Even (Fintype.card (↥({r}ᶜ : Set V))) := by
    rw [Fintype.card_compl_set,show Fintype.card (↥({r} : Set V)) = 1 from
      Fintype.card_subtype_eq r,Nat.even_iff]
    rw [Nat.even_iff] at even
    omega
  obtain ⟨f,d,odd,ne,uniq⟩ := odd_edge_even_core _ c h
  exact odd_edge_restore_vertex G r {r}ᶜ (fun _ => Iff.rfl) f d odd ne uniq

theorem odd_edge_from_connected {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (conn : ∀ (S : Set V) [Fintype S] (G : SimpleGraph S) [DecidableRel G.Adj],
      G.Connected → ∃ g : Sym2 S → Fin 4, ∀ v, ∀ j : Fin 4,
        ((G.neighborFinset v).filter fun w => g s(v,w) = j) = ∅ ∨
        Odd ((G.neighborFinset v).filter fun w => g s(v,w) = j).card) :
    ∃ g : Sym2 V → Fin 4, ∀ v, ∀ j : Fin 4,
      ((H.neighborFinset v).filter fun w => g s(v,w) = j) = ∅ ∨
      Odd ((H.neighborFinset v).filter fun w => g s(v,w) = j).card := by
  classical
  have col (C : H.ConnectedComponent) :=
    conn C.supp (H.induce C.supp) C.connected_toSimpleGraph
  choose f hf using col
  let E := Σ C : H.ConnectedComponent, Sym2 C.supp
  let inc : E → Sym2 V := fun e => e.2.map Subtype.val
  have inj : Function.Injective inc := by
    rintro ⟨C,e⟩ ⟨D,b⟩ h
    change Sym2.map Subtype.val e = Sym2.map Subtype.val b at h
    have ne : ∃ x, x ∈ e :=
      Sym2.inductionOn e (fun x y => ⟨x,Sym2.mem_mk_left x y⟩)
    obtain ⟨x,hx⟩ := ne
    have hm : x.val ∈ Sym2.map Subtype.val e := Sym2.mem_map.mpr ⟨x,hx,rfl⟩
    rw [h] at hm
    obtain ⟨y,_,hy⟩ := Sym2.mem_map.mp hm
    have eq : C = D := by
      have h₁ := (C.mem_supp_iff x.val).mp x.property
      have h₂ := (D.mem_supp_iff y.val).mp y.property
      rw [hy] at h₂
      exact h₁.symm.trans h₂
    subst D
    have eb : e = b := Sym2.map.injective Subtype.val_injective h
    rw [eb]
  let c : E → Fin 4 := fun e => f e.1 e.2
  let g := Function.extend inc c (fun _ => 0)
  have gc (C : H.ConnectedComponent) (x y : C.supp) :
      g s(x.val,y.val) = f C s(x,y) :=
    inj.extend_apply c (fun _ => 0) ⟨C,s(x,y)⟩
  refine ⟨g,?_⟩
  intro v j
  let C := H.connectedComponentMk v
  let x : C.supp := ⟨v,rfl⟩
  have eq :
      (((H.induce C.supp).neighborFinset x).filter fun w => f C s(x,w) = j).card =
      ((H.neighborFinset v).filter fun w => g s(v,w) = j).card := by
    refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨(H.mem_neighborFinset v w.val).mpr
        (((H.induce C.supp).mem_neighborFinset x w).mp hm),(gc C x w).trans he⟩
    · intro u _ w _ h
      exact Subtype.ext h
    · intro w hw
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hw
      have adj := (H.mem_neighborFinset v w).mp hm
      let y : C.supp := ⟨w,C.mem_supp_of_adj_mem_supp x.property adj⟩
      exact ⟨y, Finset.mem_filter.mpr ⟨((H.induce C.supp).mem_neighborFinset x y).mpr adj,
        (gc C x y).symm.trans he⟩,rfl⟩
  have t := hf C x j
  rw [← Finset.card_eq_zero,eq] at t
  rw [← Finset.card_eq_zero]
  exact t

theorem odd_edge_coloring_four {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∃ g : Sym2 V → Fin 4, ∀ v, ∀ j : Fin 4,
      ((H.neighborFinset v).filter fun w => g s(v,w) = j) = ∅ ∨
      Odd ((H.neighborFinset v).filter fun w => g s(v,w) = j).card := by
  apply odd_edge_from_connected H
  intro S _ G _ conn
  exact odd_edge_connected_four G conn
