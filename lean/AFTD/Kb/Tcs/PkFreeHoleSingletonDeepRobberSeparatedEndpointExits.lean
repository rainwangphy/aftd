import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.G

/-!
# pk_free_hole_singleton_deep_robber_separated_endpoint_exits

Topic: graphs   Node: 57ae73424a5a

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

For k at least six, k minus three cops starting on consecutive sites of a k-hole can capture an exterior robber if its far component is a singleton and there is no edge between its neighbors private to the first occupied site and those private to the last occupied site. This includes an independent robber neighborhood.
-/

namespace Op606Independent

def segment {V : Type*} {G : SimpleGraph V} {n : ℕ} (P : SimpleGraph.pathGraph (n+2) ↪g G) (rev : Bool) :
    SimpleGraph.pathGraph (n+1) ↪g G where
  toFun i := P ⟨if rev then n+1-i.val else i.val,by split_ifs <;> have := i.isLt <;> omega⟩
  inj' := by
    intro i j h
    have e:=congrArg Fin.val (P.injective h)
    apply Fin.ext; dsimp at e; split_ifs at e <;> have := i.isLt <;> have := j.isLt <;> omega
  map_rel_iff' := by
    intro i j
    change G.Adj (P _) (P _) ↔ _
    rw [P.map_rel_iff,SimpleGraph.pathGraph_adj,SimpleGraph.pathGraph_adj]
    dsimp; split_ifs <;> have := i.isLt <;> have := j.isLt <;> omega

theorem glue {V : Type*} {G : SimpleGraph V} {n : ℕ} (hp : IsPkFree G (n+5))
    (Q : SimpleGraph.pathGraph (n+1) ↪g G) (t : Fin 4 → V)
    (inj : Function.Injective t) (rel : ∀ i j, G.Adj (t i) (t j) ↔ (SimpleGraph.pathGraph 4).Adj i j)
    (out : ∀ i j, t i≠Q j) (cross : ∀ i j, G.Adj (t i) (Q j) ↔ i.val=3 ∧ j.val=0) : False := by
  let h (a : Fin (n+5)) := if ha : a.val<4 then t ⟨a.val,ha⟩ else Q ⟨a.val-4,by have := a.isLt; omega⟩
  apply hp
  refine ⟨{toFun:=h,inj':=?_,map_rel_iff':=?_}⟩
  · intro i j eq
    by_cases hi : i.val<4 <;> by_cases hj : j.val<4 <;> simp only [h,hi,hj,dif_pos,dif_neg,dite_false,dite_true] at eq
    · exact Fin.ext (congrArg (fun t : Fin 4 => t.val) (inj eq))
    · exact (out _ _ eq).elim
    · exact (out _ _ eq.symm).elim
    · have e:=congrArg Fin.val (Q.injective eq); apply Fin.ext; dsimp at e; omega
  · intro i j
    change G.Adj (h i) (h j) ↔ _
    rw [SimpleGraph.pathGraph_adj]
    by_cases hi : i.val<4 <;> by_cases hj : j.val<4 <;> simp only [h,hi,hj,dif_pos,dif_neg,dite_false,dite_true]
    · rw [rel,SimpleGraph.pathGraph_adj]
    · rw [cross]; dsimp; omega
    · rw [G.adj_comm,cross]; dsimp; omega
    · rw [Q.map_rel_iff,SimpleGraph.pathGraph_adj]; dsimp; omega

theorem local_cover {V : Type*} {G : SimpleGraph V} {n : ℕ} (hp : IsPkFree G (n+5))
    (P : SimpleGraph.pathGraph (n+2) ↪g G) (r p q u z : V)
    (far : ∀ i, r≠P i ∧ ¬G.Adj r (P i))
    (rp : G.Adj r p) (rq : G.Adj r q) (ru : G.Adj r u) (qz : G.Adj q z)
    (pq : p≠q) (n₁ : ¬G.Adj p q) (n₂ : ¬G.Adj p u) (n₃ : ¬G.Adj q u) (rz : ¬G.Adj r z)
    (pc : ∀ i, G.Adj p (P i) ↔ i.val=0) (qc : ∀ i, G.Adj q (P i) ↔ i.val=0)
    (uc : ∀ i, G.Adj u (P i) ↔ i.val=n+1) :
    (p=z ∨ G.Adj p z) ∨ ∃ t : Fin (n+2), t.val<n+1 ∧ (P t=z ∨ G.Adj (P t) z) := by
  classical
  by_contra! bad
  obtain ⟨⟨pz,npz⟩,miss⟩ := bad
  let last : Fin (n+2) := ⟨n+1,by omega⟩
  let prev : Fin (n+2) := ⟨n,by omega⟩
  have za (i : Fin (n+2)) (hi : i.val<n+1) : ¬G.Adj z (P i) := fun e => (miss i hi).2 e.symm
  have zo (i : Fin (n+2)) : z≠P i := by
    by_cases h : i.val<n+1
    · exact Ne.symm (miss i h).1
    · have eq : i=last := Fin.ext (by have := i.isLt; change i.val=n+1; omega)
      intro e
      apply (miss prev (by dsimp [prev]; omega)).2
      rw [e,eq]
      exact P.map_rel_iff.mpr (SimpleGraph.pathGraph_adj.mpr (.inl rfl))
  have away (x : V) (rx : G.Adj r x) (i) : x≠P i := fun eq => (far i).2 (eq ▸ rx)
  have pu : p≠u := by
    intro eq; have h := (pc 0).mpr rfl; rw [eq] at h
    have e := (uc 0).mp h; simp at e
  have qu : q≠u := by
    intro eq; have h := (qc 0).mpr rfl; rw [eq] at h
    have e := (uc 0).mp h; simp at e
  have nzr : z≠r := fun e => npz (e ▸ rp.symm)
  have nzu : z≠u := fun e => n₃ (e ▸ qz)
  have n₁' : ¬G.Adj q p := fun e => n₁ e.symm
  have n₂' : ¬G.Adj u p := fun e => n₂ e.symm
  have n₃' : ¬G.Adj u q := fun e => n₃ e.symm
  have rz' : ¬G.Adj z r := fun e => rz e.symm
  have npz' : ¬G.Adj z p := fun e => npz e.symm
  have zlast (j : Fin (n+1)) (adj : G.Adj z (segment P true j)) : j.val=0 := by
    by_contra! h
    apply za ⟨n+1-j.val,by omega⟩ (by dsimp; have := j.isLt; omega) adj
  by_cases lastEdge : G.Adj z (P last)
  · let T : Fin 4 → V := ![p,r,q,z]
    apply glue hp (segment P true) T
    · intro i j; fin_cases i <;> fin_cases j <;> simp [T,rp.ne,Ne.symm rp.ne,rq.ne,Ne.symm rq.ne,pq,Ne.symm pq,pz,Ne.symm pz,nzr,Ne.symm nzr,qz.ne,Ne.symm qz.ne] <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj,T,rp,rp.symm,rq,rq.symm,qz,qz.symm,n₁,n₁',rz,rz',npz,npz'] <;> decide
    · intro i j; fin_cases i <;> first | exact away p rp _ | exact (far _).1 | exact away q rq _ | exact zo _
    · intro i j
      fin_cases i
      · change G.Adj p (P _) ↔ _; rw [pc]; dsimp; have := j.isLt; omega
      · exact ⟨fun e => ((far _).2 e).elim,fun h => by have h':(1:ℕ)=3:=h.1; omega⟩
      · change G.Adj q (P _) ↔ _; rw [qc]; dsimp; have := j.isLt; omega
      · exact ⟨fun e => ⟨rfl,zlast j e⟩,fun h => by have ex : j=0 := Fin.ext h.2; subst j; exact lastEdge⟩
  by_cases zu : G.Adj z u
  · let T : Fin 4 → V := ![z,u,r,p]
    apply glue hp (segment P false) T
    · intro i j; fin_cases i <;> fin_cases j <;> simp [T,nzu,Ne.symm nzu,nzr,Ne.symm nzr,pz,Ne.symm pz,ru.ne,Ne.symm ru.ne,pu,Ne.symm pu,rp.ne,Ne.symm rp.ne] <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj,T,zu,zu.symm,ru,ru.symm,rp,rp.symm,n₂,n₂',rz,rz',npz,npz'] <;> decide
    · intro i j; fin_cases i <;> first | exact zo _ | exact away u ru _ | exact (far _).1 | exact away p rp _
    · intro i j
      fin_cases i
      · exact ⟨fun e => (za ⟨j.val,by have := j.isLt; omega⟩ j.isLt e).elim,fun h => by have h':(0:ℕ)=3:=h.1; omega⟩
      · change G.Adj u (P _) ↔ _; rw [uc]; dsimp; have := j.isLt; omega
      · exact ⟨fun e => ((far _).2 e).elim,fun h => by have h':(2:ℕ)=3:=h.1; omega⟩
      · change G.Adj p (P _) ↔ _; rw [pc]; simp
  · have zu' : ¬G.Adj u z := fun e => zu e.symm
    let T : Fin 4 → V := ![z,q,r,u]
    apply glue hp (segment P true) T
    · intro i j; fin_cases i <;> fin_cases j <;> simp [T,nzu,Ne.symm nzu,nzr,Ne.symm nzr,qz.ne,Ne.symm qz.ne,ru.ne,Ne.symm ru.ne,qu,Ne.symm qu,rq.ne,Ne.symm rq.ne] <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj,T,qz,qz.symm,rq,rq.symm,ru,ru.symm,n₃,n₃',rz,rz',zu,zu'] <;> decide
    · intro i j; fin_cases i <;> first | exact zo _ | exact away q rq _ | exact (far _).1 | exact away u ru _
    · intro i j
      fin_cases i
      · refine ⟨fun e => ?_,fun h => by have h':(0:ℕ)=3:=h.1; omega⟩
        have ej : j=0 := Fin.ext (zlast j e); subst j; exact (lastEdge e).elim
      · change G.Adj q (P _) ↔ _; rw [qc]; dsimp; have := j.isLt; omega
      · exact ⟨fun e => ((far _).2 e).elim,fun h => by have h':(2:ℕ)=3:=h.1; omega⟩
      · change G.Adj u (P _) ↔ _; rw [uc]; dsimp; have := j.isLt; omega

theorem from_region {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (n : ℕ) (hp : IsPkFree G (n+5))
    (P : SimpleGraph.pathGraph (n+2) ↪g G) (r : V) (far : ∀ t, r≠P t ∧ ¬G.Adj r (P t))
    (D : Set V) (rd : r∈D) (d : V) (dom : ∀ x∈D, d=x ∨ G.Adj d x)
    (boundary : ∀ x∈D, ∀ y, G.Adj x y → y∉D → ∃ t, G.Adj y (P t))
    (complete : ∀ (s : Fin (n+2)), (s.val=0 ∨ s.val=n+1) → ∀ y,
      (∃ x∈D, G.Adj x y) → (∀ i, G.Adj y (P i) ↔ i=s) → ∀ x∈D, G.Adj y x)
    (sep : ∀ x y, G.Adj r x → G.Adj r y → (∀ i, G.Adj x (P i) ↔ i.val=0) →
      (∀ i, G.Adj y (P i) ↔ i.val=n+1) → ¬G.Adj x y) :
    CopsCanWinFrom G (n+2) P r := by
  classical
  let first : Fin (n+2) := 0
  let last : Fin (n+2) := ⟨n+1,by omega⟩
  let privateAt (s : Fin (n+2)) (x : V) := G.Adj r x ∧ ∀ i, G.Adj x (P i) ↔ i=s
  have spare (s : Fin (n+2)) (hs : s.val=0 ∨ s.val=n+1) (none : ¬∃ x, privateAt s x) : CopsCanWinFrom G (n+2) P r := by
    apply Op606Rotation.walk_spare hc (fun t => P t) s D d _ dom r rd
    intro x hx y xy yo
    by_contra! no
    have only (j : Fin (n+2)) (a : G.Adj y (P j)) : j=s := by
      by_contra ne
      exact (no j ne).2 a.symm
    obtain ⟨j,aj⟩ := boundary x hx y xy yo
    have yc (i) : G.Adj y (P i) ↔ i=s := by
      refine ⟨only i,fun eq => ?_⟩
      rwa [eq,←only j aj]
    exact none ⟨y,(complete s hs y ⟨x,hx,xy⟩ yc r rd).symm,yc⟩
  by_cases a : ∃ p, privateAt first p
  swap
  · exact spare first (.inl rfl) a
  by_cases b : ∃ u, privateAt last u
  swap
  · exact spare last (.inr rfl) b
  obtain ⟨p,rp,pc⟩ := a
  obtain ⟨u,ru,uc⟩ := b
  let C := Function.update (fun t => P t) first p
  have cp : C first=p := Function.update_self ..
  let Q (i : Fin (n+2)) := if i=first then p else P ⟨i.val-1,by have := i.isLt; omega⟩
  have pp : Q first=p := if_pos rfl
  apply CopsCanWinFrom.step _ _ C
  · intro i; by_cases eq : i=first
    · subst i; exact .inr (cp ▸ ((pc first).mpr rfl).symm)
    · exact .inl (Function.update_of_ne eq _ _)
  intro q move
  by_cases caught : Op606Train.covered G C q
  · exact Op606Rotation.covered_win caught
  have rq := move.resolve_left (fun eq => caught ⟨first,.inr (by rw [cp,eq]; exact rp.symm)⟩)
  have only (i : Fin (n+2)) (e : G.Adj q (P i)) : i=first := by
    by_contra ne
    exact caught ⟨i,.inr (by rw [show C i=P i from Function.update_of_ne ne _ _]; exact e.symm)⟩
  have pd : ∀ x∈D,G.Adj p x := complete first (.inl rfl) p ⟨r,rd,rp⟩ pc
  have qo : q∉D := fun h => caught ⟨first,.inr (cp ▸ pd q h)⟩
  obtain ⟨i,qi⟩ := boundary r rd q rq qo
  have qc : ∀ t, G.Adj q (P t) ↔ t=first := fun t => ⟨only t,fun he => he ▸ (only i qi) ▸ qi⟩
  have pq : p≠q := fun he => caught ⟨first,.inl (cp.trans he)⟩
  apply CopsCanWinFrom.step _ _ Q
  · intro i; by_cases fi : i=first
    · subst i; exact .inl (pp.trans cp.symm)
    · right; rw [show C i=P i from Function.update_of_ne fi _ _,show Q i=P ⟨i.val-1,by have := i.isLt; omega⟩ from if_neg fi]
      apply P.map_rel_iff.mpr
      have pos : i.val≠0 := fun h => fi (Fin.ext h)
      exact SimpleGraph.pathGraph_adj.mpr (.inr (by dsimp; omega))
  intro z mz
  apply Op606Rotation.covered_win
  have keep (t : Fin (n+2)) (ht : t.val<n+1) : ∃ i, Q i=P t := by
    let i : Fin (n+2) := ⟨t.val+1,by omega⟩
    have ne : i≠first := fun eq => by have h:=congrArg Fin.val eq; change t.val+1=0 at h; omega
    refine ⟨i,(if_neg ne).trans (congrArg P (Fin.ext ?_))⟩
    change t.val+1-1=t.val; omega
  rcases mz with stay|qz
  · obtain ⟨i,e⟩ := keep first (by dsimp [first]; omega)
    exact ⟨i,.inr (by rw [e,stay]; exact ((qc _).mpr rfl).symm)⟩
  have pc' (t) : G.Adj p (P t) ↔ t.val=0 := (pc t).trans Fin.ext_iff
  have qc' (t) : G.Adj q (P t) ↔ t.val=0 := (qc t).trans Fin.ext_iff
  have uc' (t) : G.Adj u (P t) ↔ t.val=n+1 := (uc t).trans Fin.ext_iff
  have npq : ¬G.Adj p q := fun h => caught ⟨first,.inr (cp ▸ h)⟩
  by_cases rz : G.Adj r z
  · by_contra no
    have onlyLast (t : Fin (n+2)) (adj : G.Adj z (P t)) : t.val=n+1 := by
      by_contra ne
      obtain ⟨i,e⟩ := keep t (by have := t.isLt; omega)
      exact no ⟨i,.inr (e ▸ adj.symm)⟩
    have zo : z∉D := fun h => no ⟨first,.inr (pp ▸ pd z h)⟩
    obtain ⟨t,zt⟩ := boundary r rd z rz zo
    have zc (j) : G.Adj z (P j) ↔ j.val=n+1 :=
      ⟨onlyLast j,fun h => (show t=j from Fin.ext ((onlyLast t zt).trans h.symm)) ▸ zt⟩
    exact sep q z rq rz qc' zc qz
  have escape := local_cover hp P r p q u z far rp rq ru qz pq npq (sep _ _ rp ru pc' uc') (sep _ _ rq ru qc' uc') rz pc' qc' uc'
  rcases escape with hit|⟨t,ht,hit⟩
  · exact ⟨first,pp ▸ hit⟩
  · obtain ⟨i,e⟩ := keep t ht; exact ⟨i,e ▸ hit⟩

theorem from_separated_ends {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (n : ℕ) (hp : IsPkFree G (n+5))
    (P : SimpleGraph.pathGraph (n+2) ↪g G) (r : V) (far : ∀ t, r≠P t ∧ ¬G.Adj r (P t))
    (allNear : ∀ x, G.Adj r x → ∃ t, G.Adj x (P t))
    (sep : ∀ x y, G.Adj r x → G.Adj r y → (∀ i, G.Adj x (P i) ↔ i.val=0) →
      (∀ i, G.Adj y (P i) ↔ i.val=n+1) → ¬G.Adj x y) :
    CopsCanWinFrom G (n+2) P r := by
  apply from_region G hc n hp P r far {r} rfl r (fun x h => .inl (show x=r from h).symm) _ _ sep
  · intro x hx y xy _; exact allNear y ((show x=r from hx) ▸ xy)
  · intro s _ y h _ x hx; obtain ⟨z,hz,zy⟩ := h
    have ex : x=z := (show x=r from hx).trans (show z=r from hz).symm
    exact ex ▸ zy.symm

theorem from_path {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (n : ℕ) (hp : IsPkFree G (n+5))
    (P : SimpleGraph.pathGraph (n+2) ↪g G) (r : V) (far : ∀ t, r≠P t ∧ ¬G.Adj r (P t))
    (allNear : ∀ x, G.Adj r x → ∃ t, G.Adj x (P t)) (indep : ∀ x y, G.Adj r x → G.Adj r y → ¬G.Adj x y) :
    CopsCanWinFrom G (n+2) P r :=
  from_separated_ends G hc n hp P r far allNear (fun x y rx ry _ _ => indep x y rx ry)

def occupiedPath {V : Type*} {G : SimpleGraph V} {n : ℕ} (f : SimpleGraph.cycleGraph (n+5) ↪g G) :
    SimpleGraph.pathGraph (n+2) ↪g G where
  toFun t := Op606Rotation.block f t
  inj' := by
    intro i j eq
    have e:=congrArg Fin.val (f.injective eq)
    exact Fin.ext (by change i.val+3=j.val+3 at e; omega)
  map_rel_iff' := by
    intro i j; change G.Adj (f _) (f _) ↔ _
    rw [f.map_rel_iff,Op606Canonical.cycle_nat,SimpleGraph.pathGraph_adj]
    dsimp; omega

end Op606Independent

theorem pk_free_hole_singleton_deep_robber_separated_endpoint_exits {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) (k : ℕ) (hk : 6≤k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (sep : ∀ x y, G.Adj r x → G.Adj r y →
      (∀ i, G.Adj x (Op606Rotation.block f i) ↔ i.val=0) →
      (∀ i, G.Adj y (Op606Rotation.block f i) ↔ i.val+1=k-3) → ¬G.Adj x y) :
    CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  obtain ⟨n,eq⟩ : ∃ n, k=n+5 := ⟨k-5,by omega⟩
  subst k
  apply Op606Independent.from_separated_ends G hc n hp (Op606Independent.occupiedPath f) r (fun t => far _)
  · intro z rz
    obtain ⟨i,h⟩ := Op606Rotation.boundary_cover hk hp f far rz (single z rz)
    exact ⟨i,h.symm⟩
  · intro x y rx ry px py
    apply sep x y rx ry px
    intro i; exact (py i).trans (by omega)
