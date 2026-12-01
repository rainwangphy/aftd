import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeMiddleHoleTwoTurnDegreeThresholdExamples
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDoublePrivateDegree
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDegreeBound
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleTightArcHasBothEndpoints
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.G

/-!
# pk_free_middle_hole_exact_minimum_degree_for_two_move_evasion

Topic: graphs   Node: c2b5e15ae936

Provenance: original. Related work: OP-606, arXiv:2610.36290, Conjecture 1.1. The campaign’s middle-hole private-neighbor proof and its two-turn examples. Published train-chasing baseline: https://cdm.ucalgary.ca/article/download/71282/56712/240640, Proposition 2.1 and Corollary 2.5.

For each integer m at least three, in a finite connected graph with no induced path on m+3 vertices, place m cops at sites 3 through m+2 of an induced cycle of length m+3, one cop at each site, and place the robber at site 1. Over all such graphs and placements where the robber can evade the first two cop moves, the minimum possible degree of the robber is exactly 2m. Evasion means every legal first cop move leaves the robber uncaptured and permits a legal reply outside the closed neighborhoods of all cops.
-/

namespace Op606TwoMoves

def escapes {V : Type*} (G : SimpleGraph V) {c : Nat} (C : Fin c → V) (r : V) : Prop :=
  ∀ D : Fin c → V, (∀ i, D i=C i ∨ G.Adj (C i) (D i)) →
    ∃ z, (z=r ∨ G.Adj r z) ∧ ¬Op606Train.covered G D z

theorem private_neighbor {V : Type*} {G : SimpleGraph V} {k c : ℕ} (hk : 5 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (reply : escapes G C (f s)) (j : Fin k) (hj : 3 ≤ j.val) :
    ∃ z, G.Adj (f s) z ∧ (∀ t, z≠f t) ∧ ∀ t : Fin k, 3 ≤ t.val → (G.Adj z (f t) ↔ t=j) := by
  classical
  haveI : NeZero k := ⟨by omega⟩
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨2,by omega⟩
  let e : Fin k := ⟨k-1,by omega⟩
  let h : Fin k := ⟨3,by omega⟩
  obtain ⟨D,leg,occ,extra⟩ := Op606Private.shift hk f al j hj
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
    exact reply D leg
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
      obtain ⟨u,hu,adj⟩ := Op606Private.outside_pair hk hp g z (fun i => away (i+one))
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
      obtain ⟨t,ht,adj⟩ := Op606Private.outside_pair hk hp f z away ⟨s,sz.symm⟩
      by_cases high : 3 ≤ t.val
      · exact (only t high adj) ▸ adj
      · have eq : t=b := Fin.ext (by change t.val=2; omega)
        obtain ⟨i,hi⟩ := extra
        have az : G.Adj (f b) z := eq ▸ adj.symm
        exact (safe ⟨i,.inr (hi ▸ az)⟩).elim
  exact ⟨z,sz,away,fun t ht => ⟨only t ht,fun eq => eq ▸ zj⟩⟩

theorem forward {V : Type*} {G : SimpleGraph V} {k c : ℕ} (hk : 6 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (reply : escapes G C (f s)) (j : Fin k)
    (lo : 3<j.val) (top : j.val+1<k) : ∃ z, Op606Double.single f s j z ∧ ¬G.Adj z (f ⟨2,by omega⟩) := by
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
    exact reply D leg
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

theorem backward {V : Type*} {G : SimpleGraph V} {k c : ℕ} (hk : 6 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (reply : escapes G C (f s)) (j : Fin k)
    (lo : 3<j.val) (top : j.val+1<k) : ∃ z, Op606Double.single f s j z ∧ ¬G.Adj z (f ⟨0,by omega⟩) := by
  let g := Op606Double.reverseHole hk f
  have self : Op606Double.mirror hk s=s := Fin.ext (by simp [Op606Double.mirror,hs])
  have fixed : g s=f s := congrArg f self
  have ra : Op606Canonical.aligned g C := by
    intro t ht
    exact al (Op606Double.mirror hk t) (by dsimp [Op606Double.mirror]; split_ifs <;> have := t.isLt <;> omega)
  obtain ⟨z,⟨sz,out,only⟩,absent⟩ := forward hk hp g s hs C ra (fixed ▸ reply) (Op606Double.mirror hk j)
    (by dsimp [Op606Double.mirror]; split_ifs <;> omega) (by dsimp [Op606Double.mirror]; split_ifs <;> omega)
  have back (t : Fin k) : g (Op606Double.mirror hk t)=f t := congrArg f (Op606Double.mirror_twice hk t)
  refine ⟨z,⟨fixed ▸ sz,fun t eq => out (Op606Double.mirror hk t) (eq.trans (back t).symm),?_⟩,?_⟩
  · intro t ht
    have h := only (Op606Double.mirror hk t) (by dsimp [Op606Double.mirror]; split_ifs <;> have := t.isLt <;> omega)
    rw [back] at h
    exact h.trans ⟨fun eq => by simpa only [Op606Double.mirror_twice] using congrArg (Op606Double.mirror hk) eq,congrArg (Op606Double.mirror hk)⟩
  · exact absent

theorem replace_reply {V : Type*} {G : SimpleGraph V} {k c : ℕ} (hk : 6 ≤ k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (reply : escapes G C (f s)) (j : Fin k)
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
    exact reply D legal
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
    (al : Op606Canonical.aligned f C) (reply : escapes G C (f s)) (j : Fin k)
    (lo : 3<j.val) (top : j.val+1<k) :
    ∃ p q, Op606Double.single f s j p ∧ Op606Double.single f s j q ∧ p≠q := by
  classical
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨p,ps,missTwo⟩ := forward hk hp f s hs C al reply j lo top
  obtain ⟨q,qs,missZero⟩ := backward hk hp f s hs C al reply j lo top
  by_cases diff : p≠q
  · exact ⟨p,q,ps,qs,diff⟩
  have eq := not_not.mp diff
  subst q
  obtain ⟨sp,pout,alone⟩ := ps
  have pj := (alone j (by omega)).mpr rfl
  obtain ⟨x,sx,xout,⟨xp,non⟩,rest⟩ := replace_reply hk f s hs C al reply j lo top p sp pj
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
  obtain ⟨g,middle,other⟩ := Op606Double.swapHole f s x xout same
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

theorem lower {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k c : ℕ} (hk : 6 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1) (C : Fin c → V)
    (al : Op606Canonical.aligned f C) (reply : escapes G C (f s)) :
    2*k-6 ≤ G.degree (f s) := by
  classical
  let site (i : Fin (k-3)) : Fin k := ⟨i.val+3,by have := i.isLt; omega⟩
  let mid (i : Fin (k-5)) : Fin k := ⟨i.val+4,by have := i.isLt; omega⟩
  have high (i) : 3 ≤ (site i).val := by dsimp [site]; omega
  have mh (i) : 3 < (mid i).val := by dsimp [mid]; omega
  have mtop (i) : (mid i).val+1<k := by dsimp [mid]; have := i.isLt; omega
  choose pp qq hp' hq' different using fun i => two_singles hk hp f s hs C al reply (mid i) (mh i) (mtop i)
  choose u nu ou su using fun i => private_neighbor (by omega) hp f s hs C al reply (site i) (high i)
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

end Op606TwoMoves

theorem pk_free_middle_hole_exact_minimum_degree_for_two_move_evasion (m : Nat) (hm : 3 ≤ m) :
    IsLeast {d : Nat | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧
      IsPkFree G (m+3) ∧ ∃ (f : SimpleGraph.cycleGraph (m+3) ↪g G) (s : Fin (m+3)) (C : Fin m → V),
        s.val=1 ∧ Op606Canonical.aligned f C ∧
        (∀ D : Fin m → V, (∀ i, D i=C i ∨ G.Adj (C i) (D i)) →
          (∀ i, D i≠f s) ∧ ∃ z, (z=f s ∨ G.Adj (f s) z) ∧ ¬Op606Train.covered G D z) ∧
        Nat.card (G.neighborSet (f s))=d} (2*m) := by
  classical
  constructor
  · let f := Op606Spokes.hole hm
    let s : Fin (m+3) := ⟨1,by omega⟩
    have e : f s=Op606Spokes.hub := rfl
    refine ⟨Op606Spokes.Vert m,inferInstance,Op606Spokes.graph m,Op606Spokes.connected (by omega),
      Op606Spokes.noPath hm,f,s,Op606Spokes.rail,rfl,?_,?_,?_⟩
    · intro j hj
      let i : Fin m := ⟨j.val-3,by have := j.isLt; omega⟩
      refine ⟨i,?_⟩
      have n0 : j.val≠0 := by omega
      have n1 : j.val≠1 := by omega
      have n2 : j.val≠2 := by omega
      change Op606Spokes.rail i=Op606Spokes.holeAt hm j
      unfold Op606Spokes.holeAt
      rw [if_neg n0,if_neg n1,if_neg n2]
    · intro D leg
      rw [e]
      refine ⟨?_,Op606Spokes.no_two hm D leg⟩
      intro i eq
      rcases leg i with he|he <;> rw [eq] at he
      · cases he
      · exact he
    · rw [e,Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree]
      exact Op606Spokes.hubDegree m
  · rintro d ⟨V,inst,G,hc,hp,f,s,C,hs,aligned,survive,hd⟩
    letI : Fintype V := inst
    have h := Op606TwoMoves.lower G (by omega : 6 ≤ m + 3) hp f s hs C aligned
      (fun D legal => (survive D legal).2)
    rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree] at hd
    omega
