import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDegreeBound
import AFTD.Kb.Tcs.PkFreeHoleTightArcHasBothEndpoints
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.G

/-!
# pk_free_losing_middle_hole_double_private_degree

Topic: graphs   Node: e2fe1bee82a6

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

For k at least six, a losing robber at the middle of the three unoccupied sites of a k-hole must have degree at least 2k minus 6. At each interior occupied site there must be two distinct off-cycle robber neighbors that see that site alone among the occupied sites.
-/

namespace Op606Double

def single {V : Type*} {G : SimpleGraph V} {k : ℕ} (f : SimpleGraph.cycleGraph k ↪g G) (s j : Fin k) (z : V) :=
  G.Adj (f s) z ∧ (∀ t, z≠f t) ∧ ∀ t : Fin k, 3 ≤ t.val → (G.Adj z (f t) ↔ t=j)

theorem forward {V : Type*} {G : SimpleGraph V} {k c : ℕ} (hk : 6 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (lose : ¬CopsCanWinFrom G c C (f s)) (j : Fin k)
    (lo : 3<j.val) (top : j.val+1<k) : ∃ z, single f s j z ∧ ¬G.Adj z (f ⟨2,by omega⟩) := by
  classical
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨2,by omega⟩
  let e : Fin k := ⟨k-1,by omega⟩
  obtain ⟨D,leg,occ,extra⟩ := Op606Private.shift (by omega) f al j (by omega)
  rw [if_neg (show ¬j.val+1=k by omega)] at extra
  obtain ⟨g,hg⟩ := extra
  have ej : e≠j := fun h => by have v:=congrArg Fin.val h; change k-1=j.val at v; omega
  have ea : e≠a := fun h => by have v:=congrArg Fin.val h; change k-1=0 at v; omega
  obtain ⟨l,hl⟩ := occ e (by change 3 ≤ k-1; omega) ej
  have possible : ∃ z, (z=f s ∨ G.Adj (f s) z) ∧ ¬Op606Train.covered G D z := by
    by_contra! none
    exact lose (.step _ _ D leg (fun z hz => Op606Rotation.covered_win (none z hz)))
  obtain ⟨z,mz,safe⟩ := possible
  have bs : G.Adj (f b) (f s) := f.map_rel_iff.mpr ((Op606Canonical.cycle_nat b s).mpr
    (.inr (.inl (by change s.val+1=2; omega))))
  have sa := mz.resolve_left (fun eq => safe ⟨g,.inr (by rw [eq,hg]; exact bs)⟩)
  have miss : ¬G.Adj z (f b) := fun h => safe ⟨g,.inr (hg ▸ h.symm)⟩
  have away (t) : z≠f t := by
    intro eq
    have rel := (Op606Canonical.cycle_nat s t).mp (f.map_rel_iff.mp (eq ▸ sa))
    have tv:=t.isLt
    rcases (show t.val=0 ∨ t.val=2 by omega) with zero|two
    · have ta : t=a := Fin.ext zero
      have adj := f.map_rel_iff.mpr ((Op606Canonical.cycle_nat e a).mpr
        (.inr (.inr (.inr ⟨rfl,by dsimp [e]; omega,ea⟩))))
      exact safe ⟨l,.inr (by rw [hl,eq,ta]; exact adj)⟩
    · exact safe ⟨g,.inl (by rw [hg,eq,show t=b from Fin.ext two])⟩
  have only (t : Fin k) (ht : 3 ≤ t.val) (adj : G.Adj z (f t)) : t=j := by
    by_contra ne
    obtain ⟨i,hi⟩ := occ t ht ne
    exact safe ⟨i,.inr (hi ▸ adj.symm)⟩
  obtain ⟨w,hw,aw⟩ := Op606Private.outside_pair (by omega) hp f z away ⟨s,sa.symm⟩
  have high : 3 ≤ w.val := by
    by_contra! small
    exact miss ((show w=b from Fin.ext (by change w.val=2; omega)) ▸ aw)
  have winj : G.Adj z (f j) := (only w high aw) ▸ aw
  exact ⟨z,⟨sa,away,fun t ht => ⟨only t ht,fun eq => eq ▸ winj⟩⟩,miss⟩

def mirror {k : ℕ} (hk : 6 ≤ k) (j : Fin k) : Fin k :=
  ⟨if j.val≤2 then 2-j.val else k+2-j.val,by split_ifs <;> have := j.isLt <;> omega⟩

theorem mirror_twice {k : ℕ} (hk : 6 ≤ k) (j : Fin k) : mirror hk (mirror hk j)=j := by
  apply Fin.ext
  dsimp [mirror]
  split_ifs <;> have := j.isLt <;> omega

def reverseHole {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 6 ≤ k) (f : SimpleGraph.cycleGraph k ↪g G) :
    SimpleGraph.cycleGraph k ↪g G where
  toFun t := f (mirror hk t)
  inj' := fun x y eq => by simpa only [mirror_twice] using congrArg (mirror hk) (f.injective eq)
  map_rel_iff' := by
    intro i j
    change G.Adj (f (mirror hk i)) (f (mirror hk j)) ↔ _
    rw [f.map_rel_iff,Op606Canonical.cycle_nat,Op606Canonical.cycle_nat]
    simp only [ne_eq,Fin.ext_iff]
    dsimp [mirror]
    split_ifs <;> have := i.isLt <;> have := j.isLt <;> omega

theorem backward {V : Type*} {G : SimpleGraph V} {k c : ℕ} (hk : 6 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (lose : ¬CopsCanWinFrom G c C (f s)) (j : Fin k)
    (lo : 3<j.val) (top : j.val+1<k) : ∃ z, single f s j z ∧ ¬G.Adj z (f ⟨0,by omega⟩) := by
  let g := reverseHole hk f
  have self : mirror hk s=s := Fin.ext (by simp [mirror,hs])
  have fixed : g s=f s := congrArg f self
  have ra : Op606Canonical.aligned g C := by
    intro t ht
    exact al (mirror hk t) (by dsimp [mirror]; split_ifs <;> have := t.isLt <;> omega)
  obtain ⟨z,⟨sz,out,only⟩,absent⟩ := forward hk hp g s hs C ra (fixed ▸ lose) (mirror hk j)
    (by dsimp [mirror]; split_ifs <;> omega) (by dsimp [mirror]; split_ifs <;> omega)
  have back (t : Fin k) : g (mirror hk t)=f t := congrArg f (mirror_twice hk t)
  refine ⟨z,⟨fixed ▸ sz,fun t eq => out (mirror hk t) (eq.trans (back t).symm),?_⟩,?_⟩
  · intro t ht
    have h := only (mirror hk t) (by dsimp [mirror]; split_ifs <;> have := t.isLt <;> omega)
    rw [back] at h
    exact h.trans ⟨fun eq => by simpa only [mirror_twice] using congrArg (mirror hk) eq,congrArg (mirror hk)⟩
  · exact absent

theorem swapHole {V : Type*} {G : SimpleGraph V} {k : ℕ} (f : SimpleGraph.cycleGraph k ↪g G)
    (s : Fin k) (x : V) (out : ∀ t, x≠f t)
    (same : ∀ t, t≠s → (G.Adj x (f t) ↔ (SimpleGraph.cycleGraph k).Adj s t)) :
    ∃ g : SimpleGraph.cycleGraph k ↪g G, g s=x ∧ ∀ t, t≠s → g t=f t := by
  let h (i : Fin k) := if i=s then x else f i
  have inj : Function.Injective h := by
    intro i j eq
    by_cases a : i=s <;> by_cases b : j=s <;> simp [h,a,b] at eq ⊢
    all_goals first | exact eq | exact (out _ eq).elim | exact (out _ eq.symm).elim | exact f.injective eq
  let g : SimpleGraph.cycleGraph k ↪g G := {
    toFun := h
    inj' := inj
    map_rel_iff' := by
      intro i j
      by_cases a : i=s <;> by_cases b : j=s
      · simp [h,a,b]
      · simpa [h,a,b] using same j b
      · change G.Adj (h i) (h j) ↔ _
        rw [show h i=f i from if_neg a,show h j=x from if_pos b,b,G.adj_comm,(SimpleGraph.cycleGraph k).adj_comm]
        exact same i a
      · simpa [h,a,b] using (f.map_rel_iff : G.Adj (f i) (f j) ↔ _) }
  exact ⟨g,by simp [g,h],fun t ht => by simp [g,h,ht]⟩

theorem replace_reply {V : Type*} {G : SimpleGraph V} {k c : ℕ} (hk : 6 ≤ k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (lose : ¬CopsCanWinFrom G c C (f s)) (j : Fin k)
    (lo : 3<j.val) (top : j.val+1<k) (p : V) (sp : G.Adj (f s) p) (pj : G.Adj p (f j)) :
    ∃ x, G.Adj (f s) x ∧ (∀ t, x≠f t) ∧ (x≠p ∧ ¬G.Adj x p) ∧ ∀ t : Fin k, 3 ≤ t.val → t≠j → ¬G.Adj x (f t) := by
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
  refine ⟨x,sx,?_,⟨fun eq => safe ⟨guard,.inl (dp.trans eq.symm)⟩,fun e => safe ⟨guard,.inr (dp ▸ e.symm)⟩⟩,avoid⟩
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


theorem two_singles {V : Type*} {G : SimpleGraph V} {k c : ℕ} (hk : 6 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (lose : ¬CopsCanWinFrom G c C (f s)) (j : Fin k)
    (lo : 3<j.val) (top : j.val+1<k) :
    ∃ p q, single f s j p ∧ single f s j q ∧ p≠q := by
  classical
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨p,ps,missTwo⟩ := forward hk hp f s hs C al lose j lo top
  obtain ⟨q,qs,missZero⟩ := backward hk hp f s hs C al lose j lo top
  by_cases diff : p≠q
  · exact ⟨p,q,ps,qs,diff⟩
  have eq := not_not.mp diff
  subst q
  obtain ⟨sp,pout,alone⟩ := ps
  have pj := (alone j (by omega)).mpr rfl
  obtain ⟨x,sx,xout,⟨xp,non⟩,rest⟩ := replace_reply hk f s hs C al lose j lo top p sp pj
  by_cases link : G.Adj x (f j)
  · refine ⟨p,x,⟨sp,pout,alone⟩,⟨sx,xout,?_⟩,Ne.symm xp⟩
    intro t ht
    exact ⟨fun h => by by_contra ne; exact rest t ht ne h,fun e => e ▸ link⟩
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
  obtain ⟨g,middle,other⟩ := swapHole f s x xout same
  have just (t : Fin k) (e : G.Adj p (g t)) : t=j := by
    by_cases ts : t=s
    · rw [ts,middle] at e; exact (non e.symm).elim
    rw [other t ts] at e
    by_cases high : 3 ≤ t.val
    · exact (alone t high).mp e
    have ns : t.val≠s.val := fun h => ts (Fin.ext h)
    rcases (show t.val=0 ∨ t.val=2 by omega) with h|h
    · exact (missZero ((show t=(⟨0,by omega⟩ : Fin k) from Fin.ext h) ▸ e)).elim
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

end Op606Double

theorem pk_free_losing_middle_hole_double_private_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k c : ℕ} (hk : 6 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (lose : ¬CopsCanWinFrom G c C (f s)) :
    2*k-6 ≤ G.degree (f s) := by
  classical
  let site (i : Fin (k-3)) : Fin k := ⟨i.val+3,by have := i.isLt; omega⟩
  let mid (i : Fin (k-5)) : Fin k := ⟨i.val+4,by have := i.isLt; omega⟩
  have high (i) : 3 ≤ (site i).val := by dsimp [site]; omega
  have mh (i) : 3 < (mid i).val := by dsimp [mid]; omega
  have mtop (i) : (mid i).val+1<k := by dsimp [mid]; have := i.isLt; omega
  choose pp qq hp' hq' different using fun i => Op606Double.two_singles hk hp f s hs C al lose (mid i) (mh i) (mtop i)
  choose u nu ou su using fun i => Op606Private.private_neighbor (by omega) hp f s hs C al lose (site i) (high i)
  let v (i : Fin (k-5)) := if pp i=u ⟨i.val+1,by have := i.isLt; omega⟩ then qq i else pp i
  have vs (i) : Op606Double.single f s (mid i) (v i) := by dsimp [v]; split_ifs <;> first | exact hp' _ | exact hq' _
  have apart (i) : v i≠u ⟨i.val+1,by have := i.isLt; omega⟩ := by
    dsimp [v]; split_ifs with he
    · exact fun eq => different i (he.trans eq.symm)
    · exact he
  have un : Function.Injective u := by
    intro i j eq
    have e := (su i (site j) (high j)).mp (eq ▸ (su j (site j) (high j)).mpr rfl)
    have val := congrArg Fin.val e
    exact Fin.ext (by dsimp [site] at val; omega)
  have vn : Function.Injective v := by
    intro i j eq
    have e := ((vs i).2.2 (mid j) (by have := mh j; omega)).mp
      (eq ▸ ((vs j).2.2 (mid j) (by have := mh j; omega)).mpr rfl)
    have val := congrArg Fin.val e
    exact Fin.ext (by dsimp [mid] at val; omega)
  let A := Finset.univ.image u
  let B := Finset.univ.image v
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z inA inB
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp inA
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp inB
    have same := hi.trans hj.symm
    have e := (su i (mid j) (by have := mh j; omega)).mp
      (same ▸ ((vs j).2.2 (mid j) (by have := mh j; omega)).mpr rfl)
    have val := congrArg Fin.val e
    have ii : i=⟨j.val+1,by have := j.isLt; omega⟩ := Fin.ext (by dsimp [mid,site] at val; dsimp; omega)
    exact apart j (same.symm.trans (congrArg u ii))
  have ext (t : Fin k) : f t∉A∪B := by
    intro h
    rcases Finset.mem_union.mp h with ha|hb
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp ha; exact ou i t eq
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hb; exact (vs i).2.1 t eq
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨2,by omega⟩
  have neq : f a≠f b := fun eq => by have h:=congrArg Fin.val (f.injective eq); change 0=2 at h; omega
  have ea : G.Adj (f s) (f a) := f.map_rel_iff.mpr ((Op606Canonical.cycle_nat s a).mpr (.inr (.inl (by simpa [a] using hs.symm))))
  have eb : G.Adj (f s) (f b) := f.map_rel_iff.mpr ((Op606Canonical.cycle_nat s b).mpr (.inl (by change s.val+1=2; omega)))
  have sub : insert (f a) (insert (f b) (A∪B))⊆G.neighborFinset (f s) := by
    intro z hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hz with rfl|hh
    · exact ea
    rcases Finset.mem_insert.mp hh with rfl|hh
    · exact eb
    rcases Finset.mem_union.mp hh with ha|hb
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha; exact nu i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb; exact (vs i).1
  have le := Finset.card_le_card sub
  simp [neq,ext,Finset.card_union_of_disjoint dis,A,B,Finset.card_image_of_injective _ un,Finset.card_image_of_injective _ vn] at le
  omega
