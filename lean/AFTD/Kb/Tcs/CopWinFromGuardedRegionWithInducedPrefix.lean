import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# cop_win_from_guarded_region_with_induced_prefix

Topic: graphs   Node: bce27b809cba

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

In a graph without an induced k-vertex path, suppose a cop placement guards the boundary of a connected robber region. Some cops are stacked at the tip of an induced path outside the region, and only its tip touches the region. Capture follows when the path length plus the number of stacked cops plus two equals k.
-/

namespace Op606Train

def grow {V : Type*} {G : SimpleGraph V} {d : ℕ} (f : SimpleGraph.pathGraph (d+1) ↪g G)
    (w : V) (apart : ∀ i, w≠f i) (link : ∀ i, G.Adj w (f i) ↔ i=0) :
    SimpleGraph.pathGraph (d+1+1) ↪g G where
  toFun := Fin.cons w f
  inj' := by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact fun _ => rfl
    · exact fun h => (apart b h).elim
    · exact fun h => (apart a h.symm).elim
    · exact fun h => congrArg Fin.succ (f.injective h)
  map_rel_iff' := by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp
    · change G.Adj w (f b) ↔ _
      rw [link,SimpleGraph.pathGraph_adj,Fin.ext_iff]
      simp
    · change G.Adj (f a) w ↔ _
      rw [G.adj_comm,link,SimpleGraph.pathGraph_adj,Fin.ext_iff]
      simp
    · change G.Adj (f a) (f b) ↔ _
      simp only [f.map_rel_iff,SimpleGraph.pathGraph_adj,Fin.val_succ]
      omega

def cut {V : Type*} (G : SimpleGraph V) (S : Set V) (v : V) : Set V :=
  {z | z∈S ∧ ¬G.Adj v z}

theorem scan {V : Type*} (G : SimpleGraph V) (S : Set V) (v : V) {x y : S}
    (p : (G.induce S).Walk x y) (hy : ¬G.Adj v y.val) :
    (∃ (w : S) (u : cut G S v), G.Adj v w.val ∧ G.Adj w.val u.val ∧
        (G.induce (cut G S v)).Reachable u ⟨y.val,y.property,hy⟩) ∨
    (∃ h : ¬G.Adj v x.val, (G.induce (cut G S v)).Reachable ⟨x.val,x.property,h⟩ ⟨y.val,y.property,hy⟩) := by
  induction p with
  | nil => exact .inr ⟨hy,SimpleGraph.Reachable.rfl⟩
  | @cons x y z e _ ih =>
    rcases ih hy with good|⟨ny,walk⟩
    · exact .inl good
    · by_cases hx : G.Adj v x.val
      · exact .inl ⟨x,⟨y.val,y.property,ny⟩,hx,e,walk⟩
      · have edge : (G.induce (cut G S v)).Adj ⟨x.val,x.property,hx⟩ ⟨y.val,y.property,ny⟩ := e
        exact .inr ⟨hx,edge.reachable.trans walk⟩

def covered {V : Type*} (G : SimpleGraph V) {c : ℕ} (C : Fin c → V) (z : V) :=
  ∃ i, C i=z ∨ G.Adj (C i) z

theorem play {V : Type*} {G : SimpleGraph V} {c k : ℕ} (hp : IsPkFree G k) (l : ℕ) :
    ∀ {d : ℕ} (f : SimpleGraph.pathGraph (d+1) ↪g G) (S : Set V) (C : Fin c → V) (M : Finset (Fin c))
      (r : S), M.card=l+1 → d+l+3=k → (∀ i∈M, C i=f 0) →
      (∀ x∈S, ∀ i, x≠f i) → (∀ x∈S, ∀ i, i≠0 → ¬G.Adj x (f i)) →
      (∀ x∈S, ∀ z, G.Adj x z → z∉S → covered G C z) →
      (∃ u : S, G.Adj (f 0) u.val ∧ (G.induce S).Reachable u r) →
      CopsCanWinFrom G c C r.val := by
  classical
  induction l with
  | zero =>
    intro d f S C M r size total stacked apart past boundary access
    obtain ⟨i,im⟩ := Finset.card_pos.mp (show 0<M.card by omega)
    by_cases sees : G.Adj (f 0) r.val
    · exact Op606Rotation.covered_win ⟨i,.inr (stacked i im ▸ sees)⟩
    obtain ⟨u,hu,hp'⟩ := access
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
      exact (hp emb).elim
    · exact (h hu).elim
  | succ l ih =>
    intro d f S C M r size total stacked apart past boundary access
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

end Op606Train

theorem cop_win_from_guarded_region_with_induced_prefix {V : Type*} (G : SimpleGraph V) {k c d : ℕ}
    (hp : IsPkFree G k) (f : SimpleGraph.pathGraph (d+1) ↪g G) (S : Set V) (conn : (G.induce S).Preconnected)
    (C : Fin c → V) (M : Finset (Fin c)) (hm : M.Nonempty) (total : d+M.card+2=k)
    (stacked : ∀ i∈M, C i=f 0) (away : ∀ x∈S, ∀ i, x≠f i)
    (past : ∀ x∈S, ∀ i, i≠0 → ¬G.Adj x (f i)) (meet : ∃ x∈S, G.Adj (f 0) x)
    (boundary : ∀ x∈S, ∀ z, G.Adj x z → z∉S → ∃ i, C i=z ∨ G.Adj (C i) z) :
    ∀ r∈S, CopsCanWinFrom G c C r := by
  obtain ⟨x,hx,adj⟩ := meet
  intro r hr
  have hM := Finset.card_pos.mpr hm
  exact Op606Train.play hp (M.card-1) f S C M ⟨r,hr⟩ (by omega) (by omega)
    stacked away past boundary ⟨⟨x,hx⟩,adj,conn _ _⟩
