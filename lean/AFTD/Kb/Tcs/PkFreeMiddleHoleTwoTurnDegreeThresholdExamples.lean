import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDoublePrivateDegree
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# pk_free_middle_hole_two_turn_degree_threshold_examples

Topic: graphs   Node: 553344d8bcef

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

For every k at least six there is a finite connected graph without an induced path on k vertices in which a robber of degree exactly 2k minus 6, at the middle of the three unoccupied sites of a k-hole, can survive the first two police moves. The cops do win from this position.
-/

namespace Op606Spokes

abbrev Vert (m : ℕ) := Unit ⊕ (Fin m ⊕ (Fin m × Bool))

def hub {m : ℕ} : Vert m := Sum.inl ()
def rail {m : ℕ} (i : Fin m) : Vert m := Sum.inr (Sum.inl i)
def spoke {m : ℕ} (i : Fin m) (b : Bool) : Vert m := Sum.inr (Sum.inr (i,b))

def edge {m : ℕ} : Vert m → Vert m → Prop
  | .inl _, .inr (.inr _) => True
  | .inr (.inr _), .inl _ => True
  | .inr (.inl i), .inr (.inl j) => (SimpleGraph.pathGraph m).Adj i j
  | .inr (.inl i), .inr (.inr (j,_)) => i=j
  | .inr (.inr (j,_)), .inr (.inl i) => i=j
  | _, _ => False

def graph (m : ℕ) : SimpleGraph (Vert m) where
  Adj := edge
  symm := by
    constructor
    rintro (a|a|⟨a,b⟩) (c|c|⟨c,d⟩) h <;> first | exact h.symm | exact h | contradiction
  loopless := ⟨by rintro (a|a|⟨a,b⟩) <;> simp [edge]⟩

theorem rail_inj {m : ℕ} : Function.Injective (@rail m) :=
  fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)

theorem spoke_neighbors {m : ℕ} (i : Fin m) (b : Bool) (z : Vert m) :
    (graph m).Adj z (spoke i b) ↔ z=hub ∨ z=rail i := by
  rcases z with u|j|⟨j,t⟩ <;> simp [graph,edge,hub,rail,spoke]

theorem connected {m : ℕ} (hm : 0 < m) : (graph m).Connected := by
  let via (x : Vert m) : (graph m).Reachable hub x := by
    rcases x with u|i|⟨i,b⟩
    · cases u; exact .refl _
    · exact ((show (graph m).Adj hub (spoke i false) from trivial).reachable).trans
        (show (graph m).Adj (spoke i false) (rail i) from rfl).reachable
    · exact (show (graph m).Adj hub (spoke i b) from trivial).reachable
  letI : Nonempty (Vert m) := ⟨hub⟩
  exact ⟨fun a b => (via a).symm.trans (via b)⟩

theorem noPath {m : ℕ} (hm : 3 ≤ m) : IsPkFree (graph m) (m+3) := by
  classical
  rintro ⟨f⟩
  let U := Finset.univ.filter (fun t : Fin (m+3) => ∃ i : Fin m, f t=rail i)
  let S := Finset.univ.filter (fun t : Fin (m+3) => ∃ i b, f t=spoke i b)
  let H := Finset.univ.filter (fun t : Fin (m+3) => f t=hub)
  have uMem (t : Fin (m+3)) : t∈U ↔ ∃ i : Fin m, f t=rail i := by simp [U]
  have sMem (t : Fin (m+3)) : t∈S ↔ ∃ i b, f t=spoke i b := by simp [S]
  have hMem (t : Fin (m+3)) : t∈H ↔ f t=hub := by simp [H]
  have total : m+3 ≤ U.card+S.card+H.card := by
    have all : (Finset.univ : Finset (Fin (m+3)))⊆U∪S∪H := by
      intro t _
      rcases h : f t with u|i|⟨i,b⟩
      · cases u; exact Finset.mem_union_right _ ((hMem _).mpr h)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((uMem _).mpr ⟨i,h⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((sMem _).mpr ⟨i,b,h⟩))
    have h := (Finset.card_le_card all).trans (Finset.card_union_le _ _)
    have h' := Finset.card_union_le U S
    simp only [Finset.card_univ,Fintype.card_fin] at h; omega
  let index (t : ↥U) : Fin m := ((uMem _).mp t.property).choose
  have atIndex (t : ↥U) : f t.val=rail (index t) := ((uMem _).mp t.property).choose_spec
  have inj : Function.Injective index := fun t u eq =>
    Subtype.ext (f.injective ((atIndex t).trans ((congrArg rail eq).trans (atIndex u).symm)))
  have small : U.card ≤ m := by simpa using Fintype.card_le_of_injective index inj
  let first : Fin (m+3) := 0
  let last : Fin (m+3) := ⟨m+2,by omega⟩
  by_cases has : ∃ h : Fin (m+3), f h=hub
  swap
  · have upper : S⊆{first,last} := by
      intro t ht
      obtain ⟨i,b,eq⟩ := (sMem t).mp ht
      by_contra ne
      have tv := t.isLt
      have pos : 0<t.val := by
        by_contra! z; exact ne (Finset.mem_insert.mpr (.inl (Fin.ext (by dsimp [first]; omega))))
      have lt : t.val+1 < m+3 := by
        by_contra! z; exact ne (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Fin.ext (by dsimp [last]; omega)))))
      let l : Fin (m+3) := ⟨t.val-1,by omega⟩
      let r : Fin (m+3) := ⟨t.val+1,lt⟩
      have touch (x : Fin (m+3)) (adj : (SimpleGraph.pathGraph (m+3)).Adj x t) : f x=rail i := by
        have h := (spoke_neighbors i b (f x)).mp (eq ▸ f.map_rel_iff.mpr adj)
        exact h.resolve_left (fun z => has ⟨_,z⟩)
      have left := touch l (SimpleGraph.pathGraph_adj.mpr (.inl (by dsimp [l]; omega)))
      have right := touch r (SimpleGraph.pathGraph_adj.mpr (.inr rfl))
      have impossible := congrArg Fin.val (f.injective (left.trans right.symm))
      dsimp [l,r] at impossible; omega
    have empty : H=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun t ht => has ⟨t,(hMem _).mp ht⟩)
    have bound := Finset.card_le_card upper
    have two : ({first,last} : Finset (Fin (m+3))).card ≤ 2 := Finset.card_le_two
    rw [empty,Finset.card_empty] at total; omega
  obtain ⟨h,fh⟩ := has
  have one : H={h} := by
    ext t; rw [hMem,Finset.mem_singleton]; exact ⟨fun e => f.injective (e.trans fh.symm),fun e => e ▸ fh⟩
  have near (t) (ht : t∈S) : t.val+1=h.val ∨ h.val+1=t.val := by
    obtain ⟨i,b,eq⟩ := (sMem t).mp ht
    apply SimpleGraph.pathGraph_adj.mp
    apply f.map_rel_iff.mp
    rw [eq,fh]; trivial
  have two : S.card≤2 := by
    let side (t : ↥S) := decide (t.val.val<h.val)
    have si : Function.Injective side := by
      intro x y eq
      have hx := near _ x.property
      have hy := near _ y.property
      apply Subtype.ext; apply Fin.ext
      have same : (x.val.val<h.val) ↔ (y.val.val<h.val) := by
        change decide (x.val.val<h.val)=decide (y.val.val<h.val) at eq
        exact decide_eq_decide.mp eq
      omega
    simpa using Fintype.card_le_of_injective side si
  rw [one,Finset.card_singleton] at total
  have uc : U.card=m := by omega
  have onto : Function.Surjective index := (Fintype.bijective_iff_injective_and_card index).mpr
    ⟨inj,by simpa using uc⟩ |>.surjective
  choose atI correct using onto
  let pos (i : Fin m) := (atI i).val
  have railAt (i) : f (pos i)=rail i := (atIndex (atI i)).trans (congrArg rail (correct i))
  have nh (i) : (pos i).val≠h.val := by
    intro he; have e := railAt i; rw [Fin.ext he,fh] at e; cases e
  have side (i j : Fin m) (adj : (SimpleGraph.pathGraph m).Adj i j) :
      (pos i).val<h.val ↔ (pos j).val<h.val := by
    have rel : (SimpleGraph.pathGraph (m+3)).Adj (pos i) (pos j) := by
      apply f.map_rel_iff.mp; rw [railAt,railAt]; exact adj
    have pn := SimpleGraph.pathGraph_adj.mp rel; have ni:=nh i; have nj:=nh j; omega
  have uniform (i j : Fin m) : (pos i).val<h.val ↔ (pos j).val<h.val := by
    letI : NeZero m := ⟨by omega⟩
    have walk := (SimpleGraph.pathGraph_preconnected m i j).some
    induction walk with
    | nil => rfl
    | cons e _ ih => exact (side _ _ e).trans ih
  have both : (∃ l∈S, l.val+1=h.val) ∧ (∃ r∈S, h.val+1=r.val) := by
    have count : 1<S.card := by omega
    obtain ⟨a,b,ha,hb,ne⟩ := Finset.one_lt_card_iff.mp count
    have av:=near _ ha; have bv:=near _ hb
    have diff : a.val≠b.val := fun e => ne (Fin.ext e)
    rcases av with al|ar <;> rcases bv with bl|br
    · omega
    · exact ⟨⟨a,ha,al⟩,⟨b,hb,br⟩⟩
    · exact ⟨⟨b,hb,bl⟩,⟨a,ha,ar⟩⟩
    · omega
  obtain ⟨⟨l,ls,lv⟩,⟨r,rs,rv⟩⟩ := both
  obtain ⟨i,a,il⟩ := (sMem l).mp ls
  obtain ⟨j,b,jr⟩ := (sMem r).mp rs
  have spokeAt (i : Fin m) (b : Bool) (t : Fin (m+3)) (e : f t=spoke i b) :
      (pos i).val+1=t.val ∨ t.val+1=(pos i).val := by
    apply SimpleGraph.pathGraph_adj.mp
    apply f.map_rel_iff.mp; rw [railAt,e]; exact rfl
  have left:=spokeAt i a l il; have right:=spokeAt j b r jr
  have ui:=uniform i j; have ni:=nh i; have nj:=nh j; omega

def holeAt {m : ℕ} (hm : 3 ≤ m) (t : Fin (m+3)) : Vert m := if t.val=0 then spoke ⟨m-1,by omega⟩ false else
    if t.val=1 then hub else if t.val=2 then spoke ⟨0,by omega⟩ false else rail ⟨t.val-3,by have := t.isLt; omega⟩
def hole {m : ℕ} (hm : 3 ≤ m) : SimpleGraph.cycleGraph (m+3) ↪g graph m where
  toFun := holeAt hm
  inj' := by
    intro i j eq
    change holeAt hm i=holeAt hm j at eq
    unfold holeAt at eq
    apply Fin.ext
    split_ifs at eq <;> first | omega | exact (by cases eq) | skip
    all_goals first
      | have h:=congrArg Fin.val (rail_inj eq); dsimp at h; omega
      | have h:=congrArg (fun v : Fin m × Bool => v.1.val) (Sum.inr.inj (Sum.inr.inj eq)); dsimp at h; omega
  map_rel_iff' := by
    intro i j
    change (graph m).Adj (holeAt hm i) (holeAt hm j) ↔ _
    rw [Op606Canonical.cycle_nat]; unfold holeAt
    have ib:=i.isLt
    have jb:=j.isLt
    split_ifs <;> simp only [graph,edge,hub,rail,spoke,SimpleGraph.pathGraph_adj,ne_eq,Fin.ext_iff,Fin.val_mk,true_iff,false_iff] <;> omega

theorem hubDegree (m : ℕ) [Fintype ((graph m).neighborSet hub)] : (graph m).degree hub=2*m := by
  rw [←SimpleGraph.card_neighborSet_eq_degree]
  let e : Fin m × Bool ≃ (graph m).neighborSet hub := {
    toFun x := ⟨spoke x.1 x.2,trivial⟩
    invFun x := match x with
      | ⟨.inl (),h⟩ => False.elim h
      | ⟨.inr (.inl _),h⟩ => False.elim h
      | ⟨.inr (.inr t),_⟩ => t
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨(u|i|⟨i,b⟩),h⟩ <;> first | exact rfl | exact h.elim }
  simpa [Nat.mul_comm] using (Fintype.card_congr e).symm

theorem no_two {m : ℕ} (hm : 3 ≤ m) (D : Fin m → Vert m)
    (legal : ∀ i, D i=rail i ∨ (graph m).Adj (rail i) (D i)) :
    ∃ z, (z=hub ∨ (graph m).Adj hub z) ∧ ¬Op606Train.covered (graph m) D z := by
  classical
  by_contra! avoid
  have nohub (i) : D i≠hub := by
    intro e; rcases legal i with eq|adj <;> rw [e] at *
    · cases eq
    · exact adj
  have must (i : Fin m) : ∃ c, D c=rail i := by
    by_contra no
    have only (b : Bool) : D i=spoke i b := by
      obtain ⟨c,hc⟩ := avoid (spoke i b) (.inr trivial)
      rcases hc with same|adj
      · have l := legal c
        rw [same] at l
        rcases l with eq|link
        · cases eq
        · have ci : c=i := link
          exact ci ▸ same
      · exact ((spoke_neighbors i b _).mp adj).elim (fun e => (nohub c e).elim) (fun e => (no ⟨c,e⟩).elim)
    have impossible := (only false).symm.trans (only true)
    cases impossible
  choose index atI using must
  have inj : Function.Injective index := fun i j eq =>
    rail_inj ((atI i).symm.trans ((congrArg D eq).trans (atI j)))
  have onto := Finite.surjective_of_injective inj
  obtain ⟨c,hc⟩ := avoid hub (.inl rfl)
  obtain ⟨i,hi⟩ := onto c
  rw [←hi,atI] at hc
  rcases hc with he|adj
  · cases he
  · exact adj

theorem win {m : ℕ} (hm : 3 ≤ m) : CopsCanWinFrom (graph m) m rail hub := by
  classical
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have ne : j≠i := fun eq => by have h:=congrArg Fin.val eq; change 1=0 at h; omega
  let C (t : Fin m) := if t=i then spoke i false else rail t
  have first : ∀ t, C t=rail t ∨ (graph m).Adj (rail t) (C t) := by
    intro t; by_cases e : t=i
    · subst t; exact .inr (by rw [show C i=spoke i false from if_pos rfl]; rfl)
    · exact .inl (if_neg e)
  have ci : C i=spoke i false := if_pos rfl
  apply CopsCanWinFrom.step _ _ C first
  intro z hz
  by_cases cov : Op606Train.covered (graph m) C z
  · exact Op606Rotation.covered_win cov
  have atOther : z=spoke i true := by
    rcases hz with eq|adj
    · exact (cov ⟨i,.inr (by rw [ci,eq]; trivial)⟩).elim
    rcases z with u|t|⟨t,b⟩
    · exact adj.elim
    · exact adj.elim
    · by_cases ti : t=i
      · subst t; cases b
        · exact (cov ⟨i,.inl ci⟩).elim
        · rfl
      · exact (cov ⟨t,.inr (by rw [show C t=rail t from if_neg ti]; rfl)⟩).elim
  let D (t : Fin m) := if t=i then hub else rail t
  apply CopsCanWinFrom.step _ _ D
  · intro t; by_cases he : t=i
    · subst t; exact .inr (by rw [ci,show D i=hub from if_pos rfl]; trivial)
    · exact .inl ((if_neg he).trans (if_neg he).symm)
  intro w hw
  apply Op606Rotation.covered_win
  rcases hw with stay|adj
  · exact ⟨i,.inr (by rw [stay,atOther,show D i=hub from if_pos rfl]; trivial)⟩
  rw [atOther] at adj
  rcases (spoke_neighbors i true w).mp adj.symm with eq|eq
  · exact ⟨i,.inl ((if_pos rfl : D i=hub).trans eq.symm)⟩
  · exact ⟨j,.inr (by rw [eq,show D j=rail j from if_neg ne]; exact SimpleGraph.pathGraph_adj.mpr (.inr rfl))⟩

end Op606Spokes

theorem pk_free_middle_hole_two_turn_degree_threshold_examples (m : ℕ) (hm : 3 ≤ m) :
    let G := Op606Spokes.graph m
    G.Connected ∧ IsPkFree G (m+3) ∧
    ∃ (f : SimpleGraph.cycleGraph (m+3) ↪g G) (s : Fin (m+3)) (C : Fin m → Op606Spokes.Vert m),
    s.val=1 ∧ Op606Canonical.aligned f C ∧
    (∀ D : Fin m → Op606Spokes.Vert m, (∀ i, D i=C i ∨ G.Adj (C i) (D i)) →
      ∃ z, (z=f s ∨ G.Adj (f s) z) ∧ ¬Op606Train.covered G D z) ∧
    CopsCanWinFrom G m C (f s) ∧ Nat.card (G.neighborSet (f s))=2*m := by
  classical
  let f := Op606Spokes.hole hm
  let s : Fin (m+3) := ⟨1,by omega⟩
  have e : f s=Op606Spokes.hub := rfl
  refine ⟨Op606Spokes.connected (by omega),Op606Spokes.noPath hm,f,s,Op606Spokes.rail,rfl,?_,?_,?_,?_⟩
  · intro j hj
    let i : Fin m := ⟨j.val-3,by have := j.isLt; omega⟩
    refine ⟨i,?_⟩
    have n0 : j.val≠0 := by omega
    have n1 : j.val≠1 := by omega
    have n2 : j.val≠2 := by omega
    change Op606Spokes.rail i=Op606Spokes.holeAt hm j
    unfold Op606Spokes.holeAt
    rw [if_neg n0,if_neg n1,if_neg n2]
  · rw [e]; exact Op606Spokes.no_two hm
  · rw [e]; exact Op606Spokes.win hm
  · rw [e,Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree]
    exact Op606Spokes.hubDegree m
