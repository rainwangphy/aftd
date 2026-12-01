import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeCopWinOfTwoVertexSeparator
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.CopWinOfGuardHandoffToInducedPrefix
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# pk_free_cop_win_of_middle_hole_states_through_edge

Topic: graphs   Node: be1658bb55d6

Provenance: helper lemma. OP-606. Train-chasing method and Proposition 2.1, https://cdm.ucalgary.ca/article/download/71282/56712/240640.

Let v and b be adjacent. Suppose the complement of the closed neighborhood of v is connected by walks and meets the neighborhood of b. For k at least five in a graph with no induced path on k vertices, it is enough to win from the middle of a three-site gap on every induced k-cycle whose last two sites in reverse order are v and b. The other k minus three consecutive sites are occupied.
-/

namespace Op606Canonical

open Op606Train

theorem cycle_nat {n : ℕ} (i j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i j ↔ i.val+1=j.val ∨ j.val+1=i.val ∨
      (i.val=0 ∧ j.val+1=n ∧ i≠j) ∨ (j.val=0 ∧ i.val+1=n ∧ i≠j) := by
  rw [SimpleGraph.cycleGraph_adj']
  rcases lt_trichotomy i j with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h,Fin.sub_val_of_le h.le]
    have h' : i.val < j.val := h
    have hi := i.isLt; have hj := j.isLt
    simp only [ne_eq,Fin.ext_iff]
    omega
  · simp [Fin.sub_val_of_le (le_refl i)]
  · rw [Fin.sub_val_of_le h.le,Fin.coe_sub_iff_lt.mpr h]
    have h' : j.val < i.val := h
    have hi := i.isLt; have hj := j.isLt
    simp only [ne_eq,Fin.ext_iff]
    omega

def loopPath {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 0<n) (p : SimpleGraph.pathGraph n ↪g G)
    (z : V) (apart : ∀ i, z≠p i) (link : ∀ i, G.Adj z (p i) ↔ i.val=0 ∨ i.val+1=n) :
    SimpleGraph.cycleGraph (n+1) ↪g G where
  toFun := Fin.cons z p
  inj' := by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact fun _ => rfl
    · exact fun h => (apart b h).elim
    · exact fun h => (apart a h.symm).elim
    · exact fun h => congrArg Fin.succ (p.injective h)
  map_rel_iff' := by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp
    · change G.Adj z (p b) ↔ _
      rw [link,cycle_nat]
      simp [Ne.symm (Fin.succ_ne_zero _),Fin.val_succ]
    · change G.Adj (p a) z ↔ _
      rw [G.adj_comm,link,cycle_nat]
      simp [Ne.symm (Fin.succ_ne_zero _),Fin.val_succ]
    · change G.Adj (p a) (p b) ↔ _
      rw [p.map_rel_iff,SimpleGraph.pathGraph_adj,cycle_nat]
      simp [Fin.val_succ]

theorem end_touch {V : Type*} {G : SimpleGraph V} {k d : ℕ} (hp : IsPkFree G k)
    (size : d+3=k) (f : SimpleGraph.pathGraph (d+1) ↪g G) (S : Set V) (r : S)
    (apart : ∀ x∈S, ∀ i, x≠f i) (past : ∀ x∈S, ∀ i, i≠0 → ¬G.Adj x (f i))
    (acc : ∃ u : S, G.Adj (f 0) u.val ∧ (G.induce S).Reachable u r) : G.Adj (f 0) r.val := by
  by_contra sees
  obtain ⟨u,hu,hp'⟩ := acc
  rcases scan G S (f 0) hp'.some sees with ⟨w,t,hw,ht,_⟩|⟨h,_⟩
  · have wl (j) : G.Adj w.val (f j) ↔ j=0 :=
      ⟨fun h => by by_contra hn; exact past _ w.property j hn h,fun h => h ▸ hw.symm⟩
    let F := grow f w.val (apart _ w.property) wl
    have ta (j) : t.val≠F j := by
      refine Fin.cases ?_ (fun h => ?_) j
      · exact fun he => t.property.2 (he ▸ hw)
      · exact apart _ t.property.1 h
    have tl (j) : G.Adj t.val (F j) ↔ j=0 := by
      refine Fin.cases ?_ (fun h => ?_) j
      · exact ⟨fun _ => rfl,fun _ => ht.symm⟩
      · have non : ¬G.Adj t.val (f h) := by
          by_cases hh : h=0
          · subst h; exact fun a => t.property.2 a.symm
          · exact past _ t.property.1 h hh
        exact ⟨fun a => (non a).elim,fun e => (Fin.succ_ne_zero _ e).elim⟩
    have emb : Nonempty (SimpleGraph.pathGraph (d+1+1+1) ↪g G) := ⟨grow F t.val ta tl⟩
    rw [show d+1+1+1=k by omega] at emb
    exact hp emb
  · exact (h hu).elim

def aligned {V : Type*} {G : SimpleGraph V} {k c : ℕ} (hole : SimpleGraph.cycleGraph k ↪g G)
    (C : Fin c → V) := ∀ j : Fin k, 3≤j.val → ∃ i, C i=hole j

def center {V : Type*} {G : SimpleGraph V} {k c : ℕ} (a b : V) :=
  ∀ (hole : SimpleGraph.cycleGraph k ↪g G) (s : Fin k), s.val=1 →
    (∃ i : Fin k, i.val+1=k ∧ hole i=a) → (∃ i : Fin k, i.val+2=k ∧ hole i=b) → ∀ C : Fin c → V,
    aligned hole C → CopsCanWinFrom G c C (hole s)

theorem terminal {V : Type*} {G : SimpleGraph V} {k c d : ℕ} (hp : IsPkFree G k)
    (a b : V) (endgame : center (G:=G) (k:=k) (c:=c) a b) (size : d+4=k)
    (f : SimpleGraph.pathGraph (d+1) ↪g G) (fa : ∃ i : Fin (d+1), i.val=d ∧ f i=a) (fb : ∃ i : Fin (d+1), i.val+1=d ∧ f i=b)
    (C : Fin c → V) (occ : ∀ j, ∃ i, C i=f j) (S : Set V) (r : S)
    (apart : ∀ x∈S, ∀ i, x≠f i) (past : ∀ x∈S, ∀ i, i≠0 → ¬G.Adj x (f i))
    (acc : ∃ u : S, G.Adj (f 0) u.val ∧ (G.induce S).Reachable u r) : CopsCanWinFrom G c C r.val := by
  classical
  subst k
  by_cases sees : G.Adj (f 0) r.val
  · obtain ⟨i,hi⟩ := occ 0
    exact Op606Rotation.covered_win ⟨i,.inr (hi ▸ sees)⟩
  obtain ⟨u,hu,acc⟩ := acc
  rcases scan G S (f 0) acc.some sees with ⟨w,t,hw,ht,walk⟩|⟨no,_⟩
  swap
  · exact (no hu).elim
  have wl (j) : G.Adj w.val (f j) ↔ j=0 :=
    ⟨fun h => by by_contra hn; exact past _ w.property j hn h,fun h => h ▸ hw.symm⟩
  let F := grow f w.val (apart _ w.property) wl
  let T := cut G S (f 0)
  have ha (x) (hx : x∈T) (j) : x≠F j := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact fun eq => hx.2 (eq ▸ hw)
    · exact apart x hx.1 i
  have hn (x) (hx : x∈T) (j) (nz : j≠0) : ¬G.Adj x (F j) := by
    revert nz
    refine Fin.cases (fun ne => (ne rfl).elim) (fun i _ => ?_) j
    by_cases eq : i=0
    · subst i; exact fun h => hx.2 h.symm
    · exact past x hx.1 i eq
  let rt : T := ⟨r.val,r.property,sees⟩
  have wr : G.Adj (F 0) r.val := end_touch hp rfl F T rt ha hn ⟨t,ht,walk⟩
  have rl (j) : G.Adj r.val (F j) ↔ j=0 :=
    ⟨fun h => by by_contra nz; exact hn _ rt.property j nz h,fun eq => eq ▸ wr.symm⟩
  let P := grow F r.val (ha _ rt.property) rl
  let dest (j : Fin (d+1)) := F j.castSucc
  let D (i : Fin c) := if h : ∃ j, C i=f j then dest h.choose else C i
  have move (i) (j) (eq : C i=f j) : D i=dest j := by
    have h : ∃ j, C i=f j := ⟨j,eq⟩
    have same := f.injective (h.choose_spec.symm.trans eq)
    simp [D,h,same]
  have legal (i) : D i=C i ∨ G.Adj (C i) (D i) := by
    by_cases h : ∃ j, C i=f j
    · obtain ⟨j,eq⟩ := h
      right
      rw [move i j eq,eq]
      change G.Adj (F j.succ) (F j.castSucc)
      apply F.map_rel_iff.mpr
      exact SimpleGraph.pathGraph_adj.mpr (.inr rfl)
    · left; simp [D,h]
  have cover (j : Fin (d+1)) : ∃ i, D i=F j.castSucc := by
    obtain ⟨i,hi⟩ := occ j
    exact ⟨i,move i j hi⟩
  by_contra loss
  have escape : ∃ z, (z=r.val ∨ G.Adj r.val z) ∧ ¬covered G D z := by
    by_contra! none
    exact loss (.step _ _ D legal (fun z hz => Op606Rotation.covered_win (none z hz)))
  obtain ⟨z,mz,safe⟩ := escape
  have misses (j : Fin (d+1)) : z≠F j.castSucc ∧ ¬G.Adj z (F j.castSucc) := by
    obtain ⟨i,hi⟩ := cover j
    exact ⟨fun eq => safe ⟨i,.inl (hi.trans eq.symm)⟩,fun e => safe ⟨i,.inr (hi ▸ e.symm)⟩⟩
  have rz : G.Adj r.val z := mz.resolve_left (fun eq => (misses 0).2 (eq ▸ wr.symm))
  let last := Fin.last (d+1)
  have neLast : z≠F last := by
    intro eq
    have lr : last≠0 := by simp [last,Fin.ext_iff]
    exact hn _ rt.property last lr (eq ▸ rz)
  have free (i) : z≠P i := by
    refine Fin.cases rz.ne.symm (fun j => ?_) i
    exact Fin.lastCases neLast (fun l => (misses l).1) j
  have endEdge : G.Adj z (F last) := by
    by_contra no
    have wit (i) : G.Adj z (P i) ↔ i=0 := by
      refine Fin.cases (by exact ⟨fun _ => rfl,fun _ => rz.symm⟩) (fun j => ?_) i
      have na : ¬G.Adj z (F j) := Fin.lastCases no (fun l => (misses l).2) j
      exact ⟨fun h => (na h).elim,fun eq => (Fin.succ_ne_zero j eq).elim⟩
    exact hp ⟨grow P z free wit⟩
  have wrap (i) : G.Adj z (P i) ↔ i.val=0 ∨ i.val+1=d+3 := by
    refine Fin.cases (by exact ⟨fun _ => .inl rfl,fun _ => rz.symm⟩) (fun j => ?_) i
    refine Fin.lastCases ?_ (fun l => ?_) j
    · exact ⟨fun _ => .inr rfl,fun _ => endEdge⟩
    · have hl := l.isLt
      change G.Adj z (F l.castSucc) ↔ l.val+1=0 ∨ l.val+1+1=d+3
      exact ⟨fun h => ((misses l).2 h).elim,by omega⟩
  let H := loopPath (by omega : 0<d+3) P z free wrap
  obtain ⟨ia,va,ea⟩ := fa
  obtain ⟨ib,vb,eb⟩ := fb
  have atA : ∃ i : Fin (d+4), i.val+1=d+4 ∧ H i=a :=
    ⟨ia.succ.succ.succ,by simp only [Fin.val_succ]; omega,ea⟩
  have atB : ∃ i : Fin (d+4), i.val+2=d+4 ∧ H i=b :=
    ⟨ib.succ.succ.succ,by simp only [Fin.val_succ]; omega,eb⟩
  have al : aligned H C := by
    intro j hj
    let i : Fin (d+1) := ⟨j.val-3,by have := j.isLt; omega⟩
    have eq : j=i.succ.succ.succ := Fin.ext (by dsimp [i]; omega)
    rw [eq]
    exact occ i
  let s := (0 : Fin (d+3)).succ
  have eq : H s=r.val := by
    change Fin.cons (α := fun _ : Fin (d+4) => V) z (fun j => P j) ((0 : Fin (d+3)).succ)=_
    rw [Fin.cons_succ]
    rfl
  exact loss (eq ▸ endgame H s (by simp [s]) atA atB C al)

theorem drive {V : Type*} {G : SimpleGraph V} {c k : ℕ} (hp : IsPkFree G k) (a b : V)
    (endgame : center (G:=G) (k:=k) (c:=c) a b) (l : ℕ) :
    ∀ {d : ℕ} (f : SimpleGraph.pathGraph (d+1) ↪g G) (S : Set V) (C : Fin c → V) (M : Finset (Fin c))
      (r : S), M.card=l+1 → d+l+4=k → (∀ i∈M, C i=f 0) →
      (∃ i : Fin (d+1), i.val=d ∧ f i=a) → (∃ i : Fin (d+1), i.val+1=d ∧ f i=b) → (∀ j, ∃ i, C i=f j) →
      (∀ x∈S, ∀ i, x≠f i) → (∀ x∈S, ∀ i, i≠0 → ¬G.Adj x (f i)) →
      (∀ x∈S, ∀ z, G.Adj x z → z∉S → covered G C z) →
      (∃ u : S, G.Adj (f 0) u.val ∧ (G.induce S).Reachable u r) →
      CopsCanWinFrom G c C r.val := by
  classical
  induction l with
  | zero =>
    intro d f S C M r _ total _ fa fb occ apart past _ acc
    exact terminal hp a b endgame (by omega) f fa fb C occ S r apart past acc
  | succ l ih =>
    intro d f S C M r size total stacked fa fb occ apart past boundary access
    obtain ⟨keep,km⟩ := Finset.card_pos.mp (show 0<M.card by omega)
    by_cases sees : G.Adj (f 0) r.val
    · exact Op606Rotation.covered_win ⟨keep,.inr (stacked keep km ▸ sees)⟩
    obtain ⟨u,hu,access⟩ := access
    rcases scan G S (f 0) access.some sees with ⟨w,t,hw,ht,walk⟩|⟨h,_⟩
    · have wl (j) : G.Adj w.val (f j) ↔ j=0 :=
        ⟨fun h => by by_contra hn; exact past _ w.property j hn h,fun h => h ▸ hw.symm⟩
      let F := grow f w.val (apart _ w.property) wl
      let S' := cut G S (f 0)
      let M' := M.erase keep
      let C' (i : Fin c) := if i∈M' then w.val else C i
      have wk : C' keep=f 0 := by simpa [C',M'] using stacked keep km
      have valid (i) : C' i=C i ∨ G.Adj (C i) (C' i) := by
        by_cases h : i∈M'
        · have hM := Finset.mem_of_mem_erase h
          exact .inr (by simpa [C',h,stacked i hM] using hw)
        · exact .inl (by simp [C',h])
      have retained (z) (cov : covered G C z) : covered G C' z := by
        obtain ⟨i,hi⟩ := cov
        by_cases h : i∈M'
        · exact ⟨keep,by simpa only [wk,stacked i (Finset.mem_of_mem_erase h)] using hi⟩
        · exact ⟨i,by simpa [C',h] using hi⟩
      have border (x) (hx : x∈S') (z) (e : G.Adj x z) (hz : z∉S') : covered G C' z := by
        by_cases h : z∈S
        · have a : G.Adj (f 0) z := by by_contra hn; exact hz ⟨h,hn⟩
          exact ⟨keep,.inr (wk ▸ a)⟩
        · exact retained z (boundary x hx.1 z e h)
      have hr : r.val∈S' := ⟨r.property,sees⟩
      apply CopsCanWinFrom.step _ _ C' valid
      intro z move
      by_cases hz : z∈S'
      · apply ih F S' C' M' ⟨z,hz⟩
        · have h := Finset.card_erase_of_mem km
          dsimp [M']; omega
        · omega
        · intro j hj; change (if j∈M' then w.val else C j)=w.val; exact if_pos hj
        · obtain ⟨j,h,eq⟩ := fa; exact ⟨j.succ,by simp [h],eq⟩
        · obtain ⟨j,h,eq⟩ := fb; exact ⟨j.succ,by simp only [Fin.val_succ]; omega,eq⟩
        · intro j
          refine Fin.cases ?_ (fun t => ?_) j
          · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<M'.card by
              have eq:=Finset.card_erase_of_mem km; dsimp [M']; omega)
            exact ⟨i,if_pos hi⟩
          · obtain ⟨i,hi⟩ := occ t
            by_cases im : i∈M'
            · exact ⟨keep,wk.trans ((stacked i (Finset.mem_of_mem_erase im)).symm.trans hi)⟩
            · exact ⟨i,(if_neg im).trans hi⟩
        · intro x hx j
          refine Fin.cases ?_ (fun i => ?_) j
          · exact fun e => hx.2 (e ▸ hw)
          · exact apart x hx.1 i
        · intro x hx j
          refine Fin.cases (fun h => (h rfl).elim) (fun i _ => ?_) j
          by_cases e : i=0
          · subst i; exact fun a => hx.2 a.symm
          · exact past x hx.1 i e
        · exact border
        · refine ⟨t,ht,?_⟩
          rcases move with he|ha
          · subst z; exact walk
          · have edge : (G.induce S').Adj ⟨r.val,hr⟩ ⟨z,hz⟩ := ha
            exact walk.trans edge.reachable
      · exact Op606Rotation.covered_win (border r.val hr z (move.resolve_left (fun e => hz (e ▸ hr))) hz)
    · exact (h hu).elim

end Op606Canonical

theorem pk_free_cop_win_of_middle_hole_states_through_edge {V : Type*} (G : SimpleGraph V)
    {k : ℕ} (hk : 5≤k) (hp : IsPkFree G k) (v b : V) (vb : G.Adj v b)
    (conn : (G.induce {z | ¬Op606Region.covers G v z}).Preconnected)
    (contact : ∃ x, ¬Op606Region.covers G v x ∧ G.Adj b x)
    (endgame : Op606Canonical.center (G:=G) (k:=k) (c:=k-3) v b) : HasCopWinStrategy G (k-3) := by
  classical
  let keep : Fin (k-3) := ⟨0,by omega⟩
  let free : Fin (k-3) := ⟨1,by omega⟩
  have diff : free≠keep := fun eq => by have h:=congrArg Fin.val eq; change 1=0 at h; omega
  let M := Finset.univ.erase keep
  let C (i : Fin (k-3)) := if i=keep then v else b
  have cv : C keep=v := if_pos rfl
  have cb : C free=b := if_neg diff
  let P := Op606Region.pair b v vb.symm
  let S := {z | ¬Op606Region.covers G v z}
  refine ⟨C,fun r => ?_⟩
  by_cases hr : r∈S
  swap
  · exact Op606Rotation.covered_win ⟨keep,cv ▸ Classical.not_not.mp hr⟩
  apply Op606Canonical.drive hp v b endgame (k-5) P S C M ⟨r,hr⟩
  · have card := Finset.card_erase_of_mem (Finset.mem_univ keep)
    simp only [Finset.card_univ,Fintype.card_fin] at card
    dsimp [M]; omega
  · omega
  · exact fun i hi => if_neg (Finset.mem_erase.mp hi).1
  · exact ⟨1,rfl,rfl⟩
  · exact ⟨0,rfl,rfl⟩
  · intro j
    fin_cases j
    · exact ⟨free,cb⟩
    · exact ⟨keep,cv⟩
  · intro x hx j
    fin_cases j
    · exact fun eq => hx (.inr (eq ▸ vb))
    · exact fun eq => hx (.inl eq.symm)
  · intro x hx j hn
    fin_cases j
    · exact (hn rfl).elim
    · exact fun e => hx (.inr e.symm)
  · exact fun _ _ z _ nz => ⟨keep,cv ▸ Classical.not_not.mp nz⟩
  · obtain ⟨x,hx,e⟩ := contact
    exact ⟨⟨x,hx⟩,e,conn _ _⟩
