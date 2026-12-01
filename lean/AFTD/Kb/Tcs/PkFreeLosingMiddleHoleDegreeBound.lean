import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleTailAttachmentOutsideShortArc
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.G

/-!
# pk_free_losing_middle_hole_degree_bound

Topic: graphs   Node: b3f3dbc9bc42

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

For k at least six, a robber who can evade from the middle of a three-site gap on a k-hole with all other sites occupied has degree at least k.
-/

namespace Op606Private

theorem outside_pair {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 5 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (z : V) (away : ∀ i, z≠f i) (touch : ∃ i, G.Adj z (f i)) :
    ∃ i : Fin k, 2 ≤ i.val ∧ G.Adj z (f i) := by
  let p : SimpleGraph.pathGraph 1 ↪g G := {
    toFun := fun _ => z
    inj' := fun _ _ _ => Subsingleton.elim _ _
    map_rel_iff' := by intro i j; fin_cases i; fin_cases j; simp }
  exact pk_free_hole_tail_attachment_outside_short_arc G (by decide : 0<1) (by omega) hp f p
    (fun _ j => away j) 0 (by decide) (fun _ _ _ => Subsingleton.elim _ _) touch

theorem apply_move {V : Type*} {G : SimpleGraph V} {k c : ℕ} (f : SimpleGraph.cycleGraph k ↪g G)
    {C : Fin c → V} (al : Op606Canonical.aligned f C) (T : Fin k → Fin k)
    (valid : ∀ s, T s=s ∨ (SimpleGraph.cycleGraph k).Adj s (T s)) :
    ∃ D : Fin c → V, (∀ i, D i=C i ∨ G.Adj (C i) (D i)) ∧ ∀ j : Fin k, 3 ≤ j.val → ∃ i, D i=f (T j) := by
  classical
  let D (i : Fin c) := if h : ∃ s, C i=f s then f (T h.choose) else C i
  have atSite (i) (s) (eq : C i=f s) : D i=f (T s) := by
    have h : ∃ s, C i=f s := ⟨s,eq⟩
    have e := f.injective (h.choose_spec.symm.trans eq)
    simp [D,h,e]
  refine ⟨D,?_,?_⟩
  · intro i; by_cases h : ∃ s, C i=f s
    · obtain ⟨s,e⟩ := h
      rw [atSite i s e,e]
      exact (valid s).imp (congrArg f) f.map_rel_iff.mpr
    · exact .inl (by simp [D,h])
  · intro j hj; obtain ⟨i,hi⟩ := al j hj; exact ⟨i,atSite i j hi⟩

theorem shift {V : Type*} {G : SimpleGraph V} {k c : ℕ} (hk : 5 ≤ k) (f : SimpleGraph.cycleGraph k ↪g G)
    {C : Fin c → V} (al : Op606Canonical.aligned f C) (j : Fin k) (hj : 3 ≤ j.val) :
    ∃ D : Fin c → V, (∀ i, D i=C i ∨ G.Adj (C i) (D i)) ∧
      (∀ t : Fin k, 3 ≤ t.val → t≠j → ∃ i, D i=f t) ∧
      (if j.val+1=k then ∃ i, D i=f ⟨0,by omega⟩ else ∃ i, D i=f ⟨2,by omega⟩) := by
  classical
  by_cases last : j.val+1=k
  · let zero : Fin k := ⟨0,by omega⟩
    let T (t : Fin k) := if t=j then zero else t
    obtain ⟨D,leg,occ⟩ := apply_move f al T (by
      intro t; by_cases he : t=j
      · subst t; right; rw [Op606Canonical.cycle_nat]
        have ne : j≠zero := by intro eq; have bad := congrArg Fin.val eq; change j.val=0 at bad; omega
        simpa only [T,if_pos rfl] using (Or.inr (Or.inr (Or.inr ⟨rfl,last,ne⟩)) :
          j.val+1=zero.val ∨ zero.val+1=j.val ∨ (j.val=0 ∧ zero.val+1=k ∧ j≠zero) ∨
          (zero.val=0 ∧ j.val+1=k ∧ j≠zero))
      · exact .inl (if_neg he))
    refine ⟨D,leg,fun t ht ne => by simpa [T,ne] using occ t ht,?_⟩
    simpa [T,zero,last] using occ j hj
  · let T (t : Fin k) : Fin k := if 3 ≤ t.val ∧ t.val ≤ j.val then ⟨t.val-1,by have := t.isLt; omega⟩ else t
    obtain ⟨D,leg,occ⟩ := apply_move f al T (by
      intro t; by_cases ht : 3 ≤ t.val ∧ t.val ≤ j.val
      · right; rw [Op606Canonical.cycle_nat]; exact .inr (.inl (by dsimp [T]; rw [if_pos ht]; dsimp; omega))
      · exact .inl (if_neg ht))
    have below (t : Fin k) (lo : 2 ≤ t.val) (lt : t.val < j.val) : ∃ i, D i=f t := by
      let s : Fin k := ⟨t.val+1,by have := j.isLt; omega⟩
      have hs : 3 ≤ s.val ∧ s.val ≤ j.val := by dsimp [s]; omega
      have eq : T s=t := by apply Fin.ext; dsimp [T]; rw [if_pos hs]; dsimp [s]
      simpa only [eq] using occ s hs.1
    refine ⟨D,leg,?_,?_⟩
    · intro t ht ne
      by_cases lt : t.val < j.val
      · exact below t (by omega) lt
      · have bound : ¬(3 ≤ t.val ∧ t.val ≤ j.val) := fun h => ne (Fin.ext (by omega))
        simpa only [T,if_neg bound] using occ t ht
    · simpa only [if_neg last] using below ⟨2,by omega⟩ (le_refl 2) (by change 2<j.val; omega)

theorem private_neighbor {V : Type*} {G : SimpleGraph V} {k c : ℕ} (hk : 5 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (lose : ¬CopsCanWinFrom G c C (f s)) (j : Fin k) (hj : 3 ≤ j.val) :
    ∃ z, G.Adj (f s) z ∧ (∀ t, z≠f t) ∧ ∀ t : Fin k, 3 ≤ t.val → (G.Adj z (f t) ↔ t=j) := by
  classical
  haveI : NeZero k := ⟨by omega⟩
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨2,by omega⟩
  let e : Fin k := ⟨k-1,by omega⟩
  let h : Fin k := ⟨3,by omega⟩
  obtain ⟨D,leg,occ,extra⟩ := shift hk f al j hj
  let cov (t : Fin k) := Op606Train.covered G D (f t)
  have hit (t u : Fin k) (on : ∃ i, D i=f t) (adj : t=u ∨ (SimpleGraph.cycleGraph k).Adj t u) : cov u := by
    obtain ⟨i,hi⟩ := on
    exact ⟨i,hi ▸ adj.imp (congrArg f) f.map_rel_iff.mpr⟩
  have edge (t u : Fin k) (adj : t.val+1=u.val ∨ u.val+1=t.val ∨
          (t.val=0 ∧ u.val+1=k ∧ t≠u) ∨ (u.val=0 ∧ t.val+1=k ∧ t≠u)) :
      t=u ∨ (SimpleGraph.cycleGraph k).Adj t u := .inr ((Op606Canonical.cycle_nat t u).mpr adj)
  have guard : cov a ∧ cov s ∧ cov b := by
    by_cases last : j.val+1=k
    · rw [if_pos last] at extra
      have nh : h≠j := by intro eq; have t:=congrArg Fin.val eq; change 3=j.val at t; omega
      exact ⟨hit a a extra (.inl rfl),hit a s extra (edge _ _ (.inl (by simpa [a] using hs.symm))),
        hit h b (occ h (by exact le_refl 3) nh) (edge _ _ (.inr (.inl rfl)))⟩
    · rw [if_neg last] at extra
      have ne : e≠j := by intro eq; have t:=congrArg Fin.val eq; change k-1=j.val at t; omega
      have ea : e≠a := by intro eq; have t:=congrArg Fin.val eq; change k-1=0 at t; omega
      exact ⟨hit e a (occ e (by change 3 ≤ k-1; omega) ne)
        (edge _ _ (.inr (.inr (.inr ⟨rfl,by dsimp [e]; omega,ea⟩)))),
        hit b s extra (edge _ _ (.inr (.inl (by change s.val+1=2; omega)))),hit b b extra (.inl rfl)⟩
  have existsReply : ∃ z, (z=f s ∨ G.Adj (f s) z) ∧ ¬Op606Train.covered G D z := by
    by_contra! no
    exact lose (.step _ _ D leg (fun z hz => Op606Rotation.covered_win (no z hz)))
  obtain ⟨z,mz,safe⟩ := existsReply
  have sz := mz.resolve_left (fun eq => safe (eq ▸ guard.2.1))
  have away (t) : z≠f t := by
    intro eq
    have rel := (Op606Canonical.cycle_nat s t).mp (f.map_rel_iff.mp (eq ▸ sz))
    have tb := t.isLt; have sb := s.isLt
    rcases (show t.val=0 ∨ t.val=2 by omega) with hz|ht
    · have ta : t=a := Fin.ext hz
      exact safe ((eq.trans (congrArg f ta)) ▸ guard.1)
    · have te : t=b := Fin.ext ht
      exact safe ((eq.trans (congrArg f te)) ▸ guard.2.2)
  have only (t : Fin k) (ht : 3 ≤ t.val) (adj : G.Adj z (f t)) : t=j := by
    by_contra ne
    obtain ⟨i,hi⟩ := occ t ht ne
    exact safe ⟨i,.inr (hi ▸ adj.symm)⟩
  have zj : G.Adj z (f j) := by
    by_cases last : j.val+1=k
    · rw [if_pos last] at extra
      let one : Fin k := ⟨1,by omega⟩
      let g := Op606Rotation.turn f one
      have zero : (0 : Fin k)+one=s := Fin.ext (by simp [one,hs])
      obtain ⟨u,hu,adj⟩ := outside_pair hk hp g z (fun i => away (i+one))
        ⟨0,by change G.Adj z (f (0+one)); rw [zero]; exact sz.symm⟩
      let t := u+one
      have calcVal : t.val=(u.val+1)%k := Fin.val_add ..
      by_cases wraps : u.val+1=k
      · have eq : t=a := Fin.ext (by rw [calcVal,wraps,Nat.mod_self])
        obtain ⟨i,hi⟩ := extra
        change G.Adj z (f t) at adj
        have az : G.Adj (f a) z := eq ▸ adj.symm
        exact (safe ⟨i,.inr (hi ▸ az)⟩).elim
      · have ht : 3 ≤ t.val := by rw [calcVal,Nat.mod_eq_of_lt (by have := u.isLt; omega)]; omega
        exact (only t ht adj) ▸ adj
    · rw [if_neg last] at extra
      obtain ⟨t,ht,adj⟩ := outside_pair hk hp f z away ⟨s,sz.symm⟩
      by_cases high : 3 ≤ t.val
      · exact (only t high adj) ▸ adj
      · have eq : t=b := Fin.ext (by change t.val=2; omega)
        obtain ⟨i,hi⟩ := extra
        have az : G.Adj (f b) z := eq ▸ adj.symm
        exact (safe ⟨i,.inr (hi ▸ az)⟩).elim
  exact ⟨z,sz,away,fun t ht => ⟨only t ht,fun eq => eq ▸ zj⟩⟩

theorem replacement_reply {V : Type*} {G : SimpleGraph V} {k c : ℕ} (hk : 6 ≤ k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (lose : ¬CopsCanWinFrom G c C (f s)) (j : Fin k)
    (lo : 3<j.val) (top : j.val+1<k) (p : V) (sp : G.Adj (f s) p) (pj : G.Adj p (f j)) :
    ∃ x, G.Adj (f s) x ∧ (∀ t, x≠f t) ∧ x≠p ∧ ∀ t : Fin k, 3 ≤ t.val → t≠j → ¬G.Adj x (f t) := by
  classical
  let D (i : Fin c) := if C i=f j then p else C i
  have legal (i) : D i=C i ∨ G.Adj (C i) (D i) := by
    by_cases eq : C i=f j
    · exact .inr (by simpa [D,eq] using pj.symm)
    · exact .inl (if_neg eq)
  obtain ⟨guard,hg⟩ := al j (by omega)
  have dp : D guard=p := if_pos hg
  have retained (t : Fin k) (ht : 3 ≤ t.val) (ne : t≠j) : ∃ i, D i=f t := by
    obtain ⟨i,hi⟩ := al t ht
    have diff : C i≠f j := fun eq => ne (f.injective (hi.symm.trans eq))
    exact ⟨i,(if_neg diff).trans hi⟩
  have ex : ∃ x, (x=f s ∨ G.Adj (f s) x) ∧ ¬Op606Train.covered G D x := by
    by_contra! no
    exact lose (.step _ _ D legal (fun x hx => Op606Rotation.covered_win (no x hx)))
  obtain ⟨x,mx,safe⟩ := ex
  have sx := mx.resolve_left (fun eq => safe ⟨guard,.inr (by rw [dp,eq]; exact sp.symm)⟩)
  have avoid (t : Fin k) (ht : 3 ≤ t.val) (ne : t≠j) : ¬G.Adj x (f t) := by
    obtain ⟨i,hi⟩ := retained t ht ne
    exact fun e => safe ⟨i,.inr (hi ▸ e.symm)⟩
  refine ⟨x,sx,?_,fun eq => safe ⟨guard,.inl (dp.trans eq.symm)⟩,avoid⟩
  intro t eq
  have rel := (Op606Canonical.cycle_nat s t).mp (f.map_rel_iff.mp (eq ▸ sx))
  have bound := t.isLt
  rcases (show t.val=0 ∨ t.val=2 by omega) with zero|two
  · let e : Fin k := ⟨k-1,by omega⟩
    have ej : e≠j := fun he => by have h:=congrArg Fin.val he; change k-1=j.val at h; omega
    have et : e≠t := fun he => by have h:=congrArg Fin.val he; change k-1=t.val at h; omega
    apply avoid e (by change 3 ≤ k-1; omega) ej
    rw [eq,G.adj_comm]
    exact f.map_rel_iff.mpr ((Op606Canonical.cycle_nat e t).mpr
      (.inr (.inr (.inr ⟨zero,by dsimp [e]; omega,et⟩))))
  · let h : Fin k := ⟨3,by omega⟩
    have hj : h≠j := fun eq => by have t:=congrArg Fin.val eq; change 3=j.val at t; omega
    apply avoid h (le_refl 3) hj
    rw [eq]
    exact f.map_rel_iff.mpr ((Op606Canonical.cycle_nat t h).mpr (.inl (by dsimp [h]; omega)))

end Op606Private

theorem pk_free_losing_middle_hole_degree_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k c : ℕ} (hk : 6 ≤ k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1)
    (C : Fin c → V) (al : Op606Canonical.aligned f C) (lose : ¬CopsCanWinFrom G c C (f s)) :
    k ≤ G.degree (f s) := by
  classical
  let site (i : Fin (k-3)) : Fin k := ⟨i.val+3,by have := i.isLt; omega⟩
  have gs (i : Fin (k-3)) : 3 ≤ (site i).val := by dsimp [site]; omega
  choose z near outside privateSite using fun i => Op606Private.private_neighbor (by omega) hp f s hs C al lose (site i) (gs i)
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨2,by omega⟩
  have ea : G.Adj (f s) (f a) := f.map_rel_iff.mpr ((Op606Canonical.cycle_nat s a).mpr (.inr (.inl (by simpa [a] using hs.symm))))
  have eb : G.Adj (f s) (f b) := f.map_rel_iff.mpr ((Op606Canonical.cycle_nat s b).mpr (.inl (by change s.val+1=2; omega)))
  let A : Finset V := Finset.univ.image z
  have inj : Function.Injective z := by
    intro i j he
    have e := (privateSite i (site j) (gs j)).mp (he ▸ (privateSite j (site j) (gs j)).mpr rfl)
    have val := congrArg Fin.val e
    exact Fin.ext (by dsimp [site] at val; omega)
  have acard : A.card=k-3 := by simp [A,Finset.card_image_of_injective _ inj]
  have out (u : Fin k) : f u∉A := by
    intro h
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
    exact outside i u he
  have neq : f a≠f b := fun eq => by have h:=congrArg Fin.val (f.injective eq); change 0=2 at h; omega
  let m : Fin (k-3) := ⟨1,by omega⟩
  obtain ⟨x,sx,xout,xp,rest⟩ := Op606Private.replacement_reply hk f s hs C al lose (site m)
    (by change 3<1+3; omega) (by change 1+3+1<k; omega) (z m) (near m) ((privateSite m (site m) (gs m)).mpr rfl)
  have xa : x∉A := by
    intro mem
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp mem
    by_cases eq : i=m
    · exact xp (he.symm.trans (congrArg z eq))
    · have ne : site i≠site m := fun e => eq (Fin.ext (by have v:=congrArg Fin.val e; dsimp [site] at v; omega))
      exact rest (site i) (gs i) ne (he ▸ (privateSite i (site i) (gs i)).mpr rfl)
  have sub : insert (f a) (insert (f b) A)⊆G.neighborFinset (f s) := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hx with rfl|rest
    · exact ea
    rcases Finset.mem_insert.mp rest with rfl|mem
    · exact eb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact near i
  have big : insert x (insert (f a) (insert (f b) A)) ⊆ G.neighborFinset (f s) :=
    Finset.insert_subset (by simpa using sx) sub
  have le := Finset.card_le_card big
  simp [out,neq,acard,xout,xa] at le
  omega
