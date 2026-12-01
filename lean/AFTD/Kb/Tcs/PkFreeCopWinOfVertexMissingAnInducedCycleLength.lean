import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeCopWinOfVertexWithoutNeighborhoodDiamondCore
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDoublePrivateDegree
import AFTD.Kb.Tcs.PkFreeHoleTightArcHasBothEndpoints
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopWinOfAlmostSimplicialVertex
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDegreeBound
import AFTD.Kb.Tcs.PkFreeCopWinOfTwoVertexSeparator
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# pk_free_cop_win_of_vertex_missing_an_induced_cycle_length

Topic: graphs   Node: 1428b22892d3

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. For the prior existential result see Confining the robber on cographs, Contributions to Discrete Mathematics 18 (2023), Proposition 2.1(4)–(5), https://cdm.ucalgary.ca/article/download/71282/56712/240640. The global forbidden-cycle result is surveyed in arXiv:2610.36290.

Let k be at least six and let G be a finite connected graph without an induced path on k vertices. If one vertex of G lies on no induced cycle of some length between four and k inclusive, then k minus three cops can capture the robber.
-/

namespace Op606Square

theorem make {V : Type*} {G : SimpleGraph V} (b u z w : V)
    (bu : G.Adj b u) (uz : G.Adj u z) (zw : G.Adj z w) (wb : G.Adj w b)
    (bz : b≠z) (uw : u≠w) (nbz : ¬G.Adj b z) (nuw : ¬G.Adj u w) :
    ∃ f : SimpleGraph.cycleGraph 4 ↪g G, f 0=b := by
  let F : Fin 4 → V := ![b,u,z,w]
  have inj : Function.Injective F := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (bu.ne eq).elim | exact (bu.ne eq.symm).elim
      | exact (uz.ne eq).elim | exact (uz.ne eq.symm).elim
      | exact (zw.ne eq).elim | exact (zw.ne eq.symm).elim
      | exact (wb.ne eq).elim | exact (wb.ne eq.symm).elim
      | exact (bz eq).elim | exact (bz eq.symm).elim
      | exact (uw eq).elim | exact (uw eq.symm).elim
  have rel : ∀ i j : Fin 4, G.Adj (F i) (F j) ↔ (SimpleGraph.cycleGraph 4).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact iff_of_false (G.loopless.irrefl _) (by decide)
    · exact iff_of_true (bu) (by decide)
    · exact iff_of_false (nbz) (by decide)
    · exact iff_of_true (wb.symm) (by decide)
    · exact iff_of_true (bu.symm) (by decide)
    · exact iff_of_false (G.loopless.irrefl _) (by decide)
    · exact iff_of_true (uz) (by decide)
    · exact iff_of_false (nuw) (by decide)
    · exact iff_of_false (fun e => nbz e.symm) (by decide)
    · exact iff_of_true (uz.symm) (by decide)
    · exact iff_of_false (G.loopless.irrefl _) (by decide)
    · exact iff_of_true (zw) (by decide)
    · exact iff_of_true (wb) (by decide)
    · exact iff_of_false (fun e => nuw e.symm) (by decide)
    · exact iff_of_true (zw.symm) (by decide)
    · exact iff_of_false (G.loopless.irrefl _) (by decide)
  exact ⟨{toFun:=F, inj':=inj, map_rel_iff':=fun {i j} => rel i j},rfl⟩

theorem middle {V : Type*} {G : SimpleGraph V} {k c : ℕ} (hk : 6≤k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (lose : ¬CopsCanWinFrom G c C (f s)) (j : Fin k) (hj : j.val+2=k) :
    ∃ g : SimpleGraph.cycleGraph 4 ↪g G, g 0=f j := by
  classical
  by_contra no
  letI : NeZero k := ⟨by omega⟩
  let a : Fin k := ⟨k-1,by omega⟩
  let z : Fin k := ⟨0,by omega⟩
  have az : a≠z := fun eq => by have h:=congrArg Fin.val eq; dsimp [a,z] at h; omega
  have aj : a≠j := fun eq => by have h:=congrArg Fin.val eq; dsimp [a] at h; omega
  have jz : j≠z := fun eq => by have h:=congrArg Fin.val eq; dsimp [z] at h; omega
  have js : j≠s := fun eq => by have h:=congrArg Fin.val eq; omega
  have ja := f.map_rel_iff.mpr ((Op606Canonical.cycle_nat j a).mpr (.inl (by dsimp [a]; omega)))
  have az' := f.map_rel_iff.mpr ((Op606Canonical.cycle_nat a z).mpr
    (.inr (.inr (.inr ⟨rfl,by dsimp [a]; omega,az⟩))))
  have njz (e : G.Adj (f j) (f z)) : False := by
    have rel := (Op606Canonical.cycle_nat j z).mp (f.map_rel_iff.mp e)
    dsimp [z] at rel; omega
  have njs (e : G.Adj (f j) (f s)) : False := by
    have rel := (Op606Canonical.cycle_nat j s).mp (f.map_rel_iff.mp e); omega
  obtain ⟨p,⟨sp,pout,alone⟩,missTwo⟩ := Op606Double.forward hk hp f s hs C al lose j (by omega) (by omega)
  have pj := (alone j (by omega)).mpr rfl
  have missZero : ¬G.Adj p (f z) := fun e => no (make (f j) (f a) (f z) p ja az' e.symm pj
    (fun eq => jz (f.injective eq)) (Ne.symm (pout a)) njz
    (fun h => aj ((alone a (by dsimp [a]; omega)).mp h.symm)))
  obtain ⟨x,sx,xout,⟨xp,non⟩,rest⟩ := Op606Double.replace_reply hk f s hs C al lose j (by omega) (by omega) p sp pj
  by_cases link : G.Adj x (f j)
  · exact no (make (f j) p (f s) x pj.symm sp.symm sx link (fun eq => js (f.injective eq)) (Ne.symm xp)
      njs (fun e => non e.symm))
  have nohigh (t : Fin k) (ht : 3 ≤ t.val) : ¬G.Adj x (f t) := by
    by_cases eq : t=j
    · simpa only [eq] using link
    · exact rest t ht eq
  let P : SimpleGraph.pathGraph 1 ↪g G := {
    toFun := fun _ => x
    inj' := fun _ _ _ => Subsingleton.elim _ _
    map_rel_iff' := by intro i j; fin_cases i; fin_cases j; simp }
  obtain ⟨zero,two⟩ := pk_free_hole_tight_arc_has_both_endpoints G (by decide : 0<1) (by omega) hp f P
    (fun _ t => xout t) 0 (by decide) (fun _ _ _ => Subsingleton.elim _ _) ⟨s,sx.symm⟩
    (fun t adj => by by_contra! high; exact nohigh t (by omega) adj)
  change G.Adj x (f ⟨0,_⟩) at zero
  change G.Adj x (f ⟨2,_⟩) at two
  have same (t : Fin k) (nt : t≠s) : G.Adj x (f t) ↔ (SimpleGraph.cycleGraph k).Adj s t := by
    have tv:=t.isLt
    have ts : t.val≠s.val := fun e => nt (Fin.ext e)
    rw [Op606Canonical.cycle_nat]
    constructor
    · intro e
      by_cases high : 3 ≤ t.val
      · exact (nohigh t high e).elim
      · omega
    · intro e
      rcases (show t.val=0 ∨ t.val=2 by omega) with h|h
      · exact (show (⟨0,by omega⟩ : Fin k)=t from Fin.ext h.symm) ▸ zero
      · exact (show (⟨2,by omega⟩ : Fin k)=t from Fin.ext h.symm) ▸ two
  obtain ⟨g,middle,other⟩ := Op606Double.swapHole f s x xout same
  have just (t : Fin k) (e : G.Adj p (g t)) : t=j := by
    by_cases ts : t=s
    · rw [ts,middle] at e; exact (non e.symm).elim
    rw [other t ts] at e
    by_cases high : 3 ≤ t.val
    · exact (alone t high).mp e
    have ns : t.val≠s.val := fun h => ts (Fin.ext h)
    rcases (show t.val=0 ∨ t.val=2 by omega) with h|h
    · exact (missZero ((show t=z from Fin.ext h) ▸ e)).elim
    · exact (missTwo ((show t=(⟨2,by omega⟩ : Fin k) from Fin.ext h) ▸ e)).elim
  let rotated := Op606Rotation.turn g j
  have external (t : Fin k) : p≠rotated t := by
    change p≠g (t+j)
    by_cases eq : t+j=s
    · rw [eq,middle]; exact Ne.symm xp
    · rw [other _ eq]; exact pout _
  have js : j≠s := fun eq => by have h:=congrArg Fin.val eq; omega
  have touch : G.Adj p (rotated 0) := by
    change G.Adj p (g (0+j)); rw [zero_add,other j js]; exact pj
  obtain ⟨u,hu,e⟩ := Op606Private.outside_pair (by omega) hp rotated p external ⟨0,touch⟩
  have wrap : u+j=j := just (u+j) e
  have uz : u=0 := add_right_cancel (wrap.trans (zero_add j).symm)
  simp [uz] at hu

theorem lengths {V : Type*} {G : SimpleGraph V} {k c l : ℕ} (hk : 6≤k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (lose : ¬CopsCanWinFrom G c C (f s)) (j : Fin k) (hj : j.val+2=k)
    (lower : 4≤l) (upper : l≤k) : ∃ g : SimpleGraph.cycleGraph l ↪g G, g ⟨0,by omega⟩=f j := by
  classical
  by_cases four : l=4
  · subst l; exact middle hk hp f s hs C al lose j hj
  by_cases full : l=k
  · subst l
    letI : NeZero k := ⟨by omega⟩
    exact ⟨Op606Rotation.turn f j,by change f (0+j)=_; rw [zero_add]⟩
  cases l with
  | zero => omega
  | succ m =>
    let t : Fin k := ⟨k+2-m,by omega⟩
    obtain ⟨p,⟨sp,out,only⟩,absent⟩ := Op606Double.backward hk hp f s hs C al lose t
      (by dsimp [t]; omega) (by dsimp [t]; omega)
    let α (i : Fin m) : Fin k := ⟨if i.val≤1 then 1-i.val else k+1-i.val,by
      have := i.isLt; split_ifs <;> omega⟩
    let P : SimpleGraph.pathGraph m ↪g G := {
      toFun:=fun i => f (α i)
      inj':=by
        intro i j eq
        have he := congrArg Fin.val (f.injective eq)
        apply Fin.ext
        have := i.isLt; have := j.isLt
        change (if i.val≤1 then 1-i.val else k+1-i.val)=(if j.val≤1 then 1-j.val else k+1-j.val) at he
        split_ifs at he <;> omega
      map_rel_iff':=by
        intro i j
        change G.Adj (f (α i)) (f (α j)) ↔ _
        rw [f.map_rel_iff,Op606Canonical.cycle_nat,SimpleGraph.pathGraph_adj]
        have hi:=i.isLt; have hj':=j.isLt
        simp only [ne_eq,Fin.ext_iff,α]
        split_ifs <;> omega }
    have ends (i : Fin m) : G.Adj p (P i) ↔ i.val=0 ∨ i.val+1=m := by
      change G.Adj p (f (α i)) ↔ _
      by_cases h : i.val=0
      · have eq : α i=s := Fin.ext (by simp [α,h,hs])
        rw [eq]
        exact iff_of_true sp.symm (.inl h)
      by_cases h' : i.val=1
      · have eq : α i=(⟨0,by omega⟩ : Fin k) := Fin.ext (by simp [α,h'])
        rw [eq]
        exact iff_of_false absent (by omega)
      have large : ¬i.val≤1 := by omega
      have eq : (α i).val=k+1-i.val := by simp [α,large]
      have hi:=i.isLt
      rw [only (α i) (by omega),Fin.ext_iff]
      change (α i).val=k+2-m ↔ _
      omega
    let Q := Op606Canonical.loopPath (by omega : 0 < m) P p (fun i => out (α i)) ends
    let u : Fin m := ⟨3,by omega⟩
    have eu : α u=j := Fin.ext (by change (if 3≤1 then 1-3 else k+1-3)=j.val; rw [if_neg (by decide : ¬(3:ℕ)≤1)]; omega)
    refine ⟨Op606Rotation.turn Q u.succ,?_⟩
    change Q (0+u.succ)=_
    rw [zero_add]
    change (Fin.cons (α := fun _ : Fin (m+1) => V) p (fun i => P i)) u.succ=_
    rw [Fin.cons_succ]
    exact congrArg f eu

end Op606Square

theorem pk_free_cop_win_of_vertex_missing_an_induced_cycle_length {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) {k : ℕ} (hk : 6≤k) (hp : IsPkFree G k) {l : ℕ} (lower : 4≤l) (upper : l≤k) (b : V) (localBound : ¬∃ g : SimpleGraph.cycleGraph l ↪g G, g ⟨0,by omega⟩=b) :
    HasCopWinStrategy G (k-3) := by
  classical
  let claim (n : ℕ) := ∀ (W : Type _) [Fintype W] (H : SimpleGraph W), Fintype.card W=n →
    H.Connected → IsPkFree H k → ∀ b : W, (¬∃ g : SimpleGraph.cycleGraph l ↪g H, g ⟨0,by omega⟩=b) → HasCopWinStrategy H (k-3)
  have all (n : ℕ) : claim n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ H size conn np b no
      by_contra lose
      have min (T : Set W) (proper : T≠Set.univ) (inside : b∈T) (ct : (H.induce T).Connected) :
          HasCopWinStrategy (H.induce T) (k-3) := by
        have ne : ∃ x, x∉T := by by_contra! full; exact proper (Set.eq_univ_of_forall full)
        obtain ⟨x,hx⟩ := ne
        apply ih (Fintype.card T) (size ▸ Fintype.card_subtype_lt hx) T (H.induce T) rfl ct _ ⟨b,inside⟩
          (fun ⟨g,hg⟩ => no ⟨g.trans (SimpleGraph.Embedding.induce T),congrArg Subtype.val hg⟩)
        rintro ⟨f⟩
        exact np ⟨f.trans (SimpleGraph.Embedding.induce T)⟩
      by_cases nb : ∃ v, H.Adj b v
      swap
      · apply lose
        refine ⟨fun _ => b,fun r => .capture _ _ ⟨⟨0,by omega⟩,?_⟩⟩
        have back {y z} (p : H.Walk y z) (eq : y=b) : y=z := by
          cases p with
          | nil => rfl
          | cons e _ => exact (nb ⟨_,eq ▸ e⟩).elim
        exact back (conn b r).some rfl
      obtain ⟨c,bc⟩ := nb
      have pair : ∃ v y, H.Adj b v ∧ H.Adj b y ∧ v≠y ∧ ¬H.Adj v y := by
        by_contra! clique
        apply lose
        apply pk_free_cop_win_of_almost_simplicial_vertex H conn (by omega) np b c bc
        intro x y bx by' _ _
        by_cases he : x=y
        · exact .inl he
        · exact .inr (clique x y bx by' he)
      obtain ⟨v,y,bv,by',vy,non⟩ := pair
      have anti := Op606Local.keep_root H conn (by omega) np lose b v bv.symm min
      have hn : ¬Op606Canonical.center (G:=H) (k:=k) (c:=k-3) v b := fun endgame =>
        lose (pk_free_cop_win_of_middle_hole_states_through_edge H (by omega) np v b bv.symm anti
          ⟨y,fun h => h.elim vy non,by'⟩ endgame)
      unfold Op606Canonical.center at hn
      push_neg at hn
      obtain ⟨f,s,hs,_,⟨j,hj,ej⟩,C,al,lost⟩ := hn
      obtain ⟨g,hg⟩ := Op606Square.lengths hk np f s hs C al lost j hj lower upper
      exact no ⟨g,hg.trans ej⟩
  exact all (Fintype.card V) V G rfl hc hp b localBound
