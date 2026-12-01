import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleSingletonLossExitOnAnyFourSites
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Vertices

/-!
# pk_free_hole_singleton_deep_robber_of_length_at_least_eight

Topic: graphs   Node: 2810c5b9709d

Provenance: original. Related work: Structural lemma for OP-606, arXiv:2610.36290, Conjecture 1.1. Loss forces one exit meeting exactly sites 0 and 3, and another meeting exactly sites 0 and 5. These yield an induced k-vertex path whether or not they are adjacent. The four-site certificate for k=9 persists under arbitrary subdivision of its marked edge, and a second certificate covers k=8.

For every integer k at least eight, let G be a connected graph with no induced path on k vertices and let f be an induced k-cycle. Place one cop at each site numbered 3 through k−1. They win against a robber outside and nonadjacent to the cycle whenever every neighbor of the robber touches the cycle.
-/

namespace Op606StretchedPath

abbrev consecutive (i j : Nat) : Prop := i+1=j ∨ j+1=i

theorem forbid {V : Type*} {G : SimpleGraph V} {k : Nat} (hk : 4≤k) (hp : IsPkFree G k)
    (F : Fin k → V) (rel : ∀ i j, G.Adj (F i) (F j) ↔ consecutive i.val j.val) : False := by
  apply hp
  have distinguish (i j : Fin k) (lt : i.val<j.val) (same : ∀ t : Fin k, consecutive i.val t.val ↔ consecutive j.val t.val) : False := by
    by_cases zero : i.val=0
    · have h:=same ⟨1,by omega⟩
      have g:=same ⟨3,by omega⟩
      dsimp [consecutive] at h g
      omega
    · have h:=same ⟨i.val-1,by have:=i.isLt; omega⟩
      dsimp [consecutive] at h
      omega
  refine ⟨{toFun:=F,inj':=?_,map_rel_iff':=fun {i j} => (rel i j).trans SimpleGraph.pathGraph_adj.symm}⟩
  intro i j eq
  have same (t : Fin k) := (rel i t).symm.trans (eq ▸ rel j t)
  rcases lt_trichotomy i.val j.val with small|equal|large
  · exact (distinguish i j small same).elim
  · exact Fin.ext equal
  · exact (distinguish j i large (fun t => (same t).symm)).elim

/-- Insert t vertices into one consecutive pair of positions in an induced-path certificate. -/
theorem stretch {V : Type*} {G : SimpleGraph V} {n t : Nat} (hn : 4≤n) (hp : IsPkFree G (n+t))
    (c : Nat) (hc : c+1<n) (P : Fin n → V) (M : Fin t → V)
    (old : ∀ i j : Fin n, G.Adj (P i) (P j) ↔ consecutive i.val j.val ∧
      (t=0 ∨ ¬((i.val=c ∧ j.val=c+1) ∨ (i.val=c+1 ∧ j.val=c))))
    (inside : ∀ i j : Fin t, G.Adj (M i) (M j) ↔ consecutive i.val j.val)
    (cross : ∀ (i : Fin n) (j : Fin t), G.Adj (P i) (M j) ↔
      (i.val=c ∧ j.val=0) ∨ (i.val=c+1 ∧ j.val+1=t)) : False := by
  let F (i : Fin (n+t)) : V := if h : i.val≤c then P ⟨i.val,by omega⟩
    else if h' : i.val≤c+t then M ⟨i.val-(c+1),by omega⟩
    else P ⟨i.val-t,by have:=i.isLt; omega⟩
  apply forbid (by omega) hp F
  intro i j
  have il:=i.isLt
  have jl:=j.isLt
  dsimp only [F]
  split_ifs <;>
    first
    | (rw [old]; dsimp only [consecutive]; omega)
    | (rw [inside]; dsimp only [consecutive]; omega)
    | (rw [cross]; dsimp only [consecutive]; omega)
    | (rw [G.adj_comm,cross]; dsimp only [consecutive]; omega)

end Op606StretchedPath

namespace Op606Long
open Op606StretchedPath

abbrev cyclic (n i j : Nat) := i+1=j ∨ j+1=i ∨ (i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n)

theorem cycle_adjacency {k : Nat} (hk : 3≤k) (i j : Fin k) :
    (SimpleGraph.cycleGraph k).Adj i j ↔ cyclic k i.val j.val := by
  rw [SimpleGraph.cycleGraph_adj']
  have hi:=i.isLt
  have hj:=j.isLt
  rcases lt_trichotomy i j with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h,Fin.sub_val_of_le h.le]
    have ij : i.val < j.val := h
    unfold cyclic
    omega
  · simp [Fin.sub_val_of_le (le_refl i),cyclic]
    omega
  · rw [Fin.sub_val_of_le h.le,Fin.coe_sub_iff_lt.mpr h]
    have ij : j.val < i.val := h
    unfold cyclic
    omega

def site {n : Nat} (t : Nat) (i : Fin n) : Fin (n+t) :=
  ⟨if i.val+1=n then i.val+t else i.val,by have:=i.isLt; split <;> omega⟩

def fill {t : Nat} (n : Nat) (j : Fin t) : Fin (n+t) :=
  ⟨n-1+j.val,by have:=j.isLt; omega⟩

theorem site_inj {n t : Nat} : Function.Injective (site (n:=n) t) := by
  intro i j eq
  have e:=congrArg Fin.val eq
  have a:=i.isLt
  have b:=j.isLt
  apply Fin.ext
  dsimp only [site] at e
  split_ifs at e <;> omega

theorem fill_ne_site {n t : Nat} (hn : 4≤n) (j : Fin t) (i : Fin n) : fill n j≠site t i := by
  intro eq
  have e:=congrArg Fin.val eq
  have a:=i.isLt
  have b:=j.isLt
  dsimp only [site,fill] at e
  split_ifs at e <;> omega

inductive Label (n : Nat) where
  | site (i : Fin n)
  | robber
  | left
  | right
deriving DecidableEq

def pen {n : Nat} : Label n → Bool
  | .site i => decide (i.val+2=n)
  | _ => false

def last {n : Nat} : Label n → Bool
  | .site i => decide (i.val+1=n)
  | _ => false

abbrev cut {n : Nat} (a b : Label n) :=
  (pen a=true ∧ last b=true) ∨ (last a=true ∧ pen b=true)

def edge {n : Nat} (P Q : Nat) (adj : Bool) : Label n → Label n → Bool
  | .site i,.site j => decide (cyclic n i.val j.val)
  | .left,.site i | .site i,.left => P.testBit i.val
  | .right,.site i | .site i,.right => Q.testBit i.val
  | .robber,.left | .robber,.right | .left,.robber | .right,.robber => true
  | .left,.right | .right,.left => adj
  | _,_ => false

def value {V : Type*} {G : SimpleGraph V} {n t : Nat} (f : SimpleGraph.cycleGraph (n+t) ↪g G)
    (r p q : V) : Label n → V
  | .site i => f (site t i)
  | .robber => r
  | .left => p
  | .right => q

def signature {V : Type*} {G : SimpleGraph V} {n t : Nat} (f : SimpleGraph.cycleGraph (n+t) ↪g G)
    (p : V) (mask : Nat) : Prop :=
  (∀ i : Fin n, G.Adj p (f (site t i)) ↔ mask.testBit i.val=true) ∧
  (∀ j : Fin t, ¬G.Adj p (f (fill n j)))

theorem old_sites {V : Type*} {G : SimpleGraph V} {n t : Nat} (hn : 4≤n)
    (f : SimpleGraph.cycleGraph (n+t) ↪g G) (i j : Fin n) :
    G.Adj (f (site t i)) (f (site t j)) ↔ cyclic n i.val j.val ∧
       (t=0 ∨ ¬cut (.site i) (.site j)) := by
  rw [f.map_rel_iff,cycle_adjacency (by omega)]
  have a:=i.isLt
  have b:=j.isLt
  simp only [site,cyclic,cut,pen,last,decide_eq_true_eq]
  split_ifs <;> omega

theorem cross_sites {V : Type*} {G : SimpleGraph V} {n t : Nat} (hn : 4≤n)
    (f : SimpleGraph.cycleGraph (n+t) ↪g G) (i : Fin n) (j : Fin t) :
    G.Adj (f (site t i)) (f (fill n j)) ↔
       (i.val+2=n ∧ j.val=0) ∨ (i.val+1=n ∧ j.val+1=t) := by
  rw [f.map_rel_iff,cycle_adjacency (by omega)]
  have a:=i.isLt
  have b:=j.isLt
  dsimp only [cyclic,site,fill]
  split_ifs <;> omega

theorem certificate {V : Type*} {G : SimpleGraph V} {n t : Nat} (hn : 4≤n)
    (hp : IsPkFree G (n+t)) (f : SimpleGraph.cycleGraph (n+t) ↪g G) (r p q : V)
    (far : ∀ i, ¬G.Adj r (f i)) (rp : G.Adj r p) (rq : G.Adj r q)
    {P Q : Nat} (ps : signature (n:=n) (t:=t) f p P) (qs : signature (n:=n) (t:=t) f q Q)
    {ad : Bool} (pq : G.Adj p q ↔ ad=true) (w : Fin n → Label n)
    (path : ∀ i j, edge P Q ad (w i) (w j)=true ↔ consecutive i.val j.val)
    (ends : t=0 ∨ ∃ c, c+1<n ∧ ∀ i, (pen (w i)=true ↔ i.val=c) ∧ (last (w i)=true ↔ i.val=c+1)) : False := by
  let F := value (n:=n) (t:=t) f r p q
  have real (a b : Label n) : G.Adj (F a) (F b) ↔ edge P Q ad a b=true ∧ (t=0 ∨ ¬cut a b) := by
    cases a <;> cases b
    all_goals first
      | exact (old_sites hn f _ _).trans (by simp only [edge,decide_eq_true_eq])
      | solve | simp [F,value,edge,cut,pen,last,G.loopless,rp,rq,rp.symm,rq.symm,pq,ps.1,qs.1,far]
      | solve | rw [G.adj_comm]; simp [F,value,edge,cut,pen,last,G.loopless,rp,rq,rp.symm,rq.symm,pq,ps.1,qs.1,far]
  rcases ends with zero|⟨c,hc,pos⟩
  · subst t
    apply forbid hn hp (fun i => F (w i))
    intro i j
    simpa only [real,or_true,true_or,and_true] using path i j
  apply stretch hn hp c hc (fun i => F (w i)) (fun j => f (fill n j))
  · intro i j
    rw [real,path]
    simp only [cut,(pos i).1,(pos i).2,(pos j).1,(pos j).2]
  · intro i j
    rw [f.map_rel_iff,cycle_adjacency (by omega)]
    have a:=i.isLt
    have b:=j.isLt
    dsimp only [fill,cyclic,consecutive]
    omega
  · intro i j
    rw [← (pos i).1,← (pos i).2]
    cases w i with
    | site a => simpa [F,value,pen,last] using cross_sites hn f a j
    | robber => simp [F,value,pen,last,far]
    | left => simp [F,value,pen,last,ps.2]
    | right => simp [F,value,pen,last,qs.2]

end Op606Long

namespace Op606Long

def mask {n : Nat} (h : Fin 4 → Fin n) (m : Fin 16) : Nat :=
  Nat.ofBits (fun i : Fin n => decide (∃ j : Fin 4, h j=i ∧ m.val.testBit j.val=true))

structure Table {V : Type*} {G : SimpleGraph V} {n t : Nat}
    (f : SimpleGraph.cycleGraph (n+t) ↪g G) (r : V) : Prop where
  large : 4≤n
  free : IsPkFree G (n+t)
  far : ∀ i, ¬G.Adj r (f i)
  start : ∃ p, G.Adj r p
  query : ∀ (h : Fin 4 → Fin n), Function.Injective h → ∀ p, G.Adj r p →
    ∃ q, G.Adj r q ∧ ¬G.Adj p q ∧ ∃ m : Fin 16, m.val≠0 ∧ signature (n:=n) (t:=t) f q (mask h m)

theorem Table.ban {V : Type*} {G : SimpleGraph V} {n t : Nat}
    {f : SimpleGraph.cycleGraph (n+t) ↪g G} {r : V} (T : Table (n:=n) (t:=t) f r)
    {p q : V} (rp : G.Adj r p) (rq : G.Adj r q) {P Q : Nat}
    (ps : signature (n:=n) (t:=t) f p P) (qs : signature (n:=n) (t:=t) f q Q)
    (ad : Bool) (pq : G.Adj p q ↔ ad=true) (w : Fin n → Label n)
    (path : ∀ i j, edge P Q ad (w i) (w j)=true ↔ Op606StretchedPath.consecutive i.val j.val)
    (ends : t=0 ∨ ∃ c, c+1<n ∧ ∀ i, (pen (w i)=true ↔ i.val=c) ∧ (last (w i)=true ↔ i.val=c+1)) : False :=
  certificate T.large T.free f r p q T.far rp rq ps qs pq w path ends

theorem table_of_loss {V : Type*} {G : SimpleGraph V} {n t : Nat} [NeZero (n+t)] (hn : 6≤n)
    (hp : IsPkFree G (n+t)) (hc : G.Connected) (f : SimpleGraph.cycleGraph (n+t) ↪g G) (r : V)
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (lose : ¬CopsCanWinFrom G (n+t-3) (Op606Rotation.block f) r) : Table (n:=n) (t:=t) f r := by
  classical
  obtain ⟨p,_,tight,_,_,_⟩:=Op606GateCount.two G hc (by omega) hp f r far single lose 0
  refine ⟨by omega,hp,fun i => (far i).2,⟨p,tight.1⟩,?_⟩
  intro h inj p rp
  let S := Finset.univ.image (fun j : Fin 4 => site t (h j))
  have size : S.card=4 := by
    have one : Function.Injective (fun j : Fin 4 => site t (h j)) := site_inj.comp inj
    exact (Finset.card_image_of_injective Finset.univ one).trans (by decide)
  obtain ⟨q,rq,_,pq,contacts⟩:=pk_free_hole_singleton_loss_exit_on_any_four_sites G (by omega) hp f r far single lose S size p rp
  let m : Fin 16 := ⟨Nat.ofBits (fun j : Fin 4 => decide (G.Adj q (f (site t (h j))))),Nat.ofBits_lt_two_pow _⟩
  have digit (j : Fin 4) : m.val.testBit j.val=true ↔ G.Adj q (f (site t (h j))) := by
    simp [m,Nat.testBit_ofBits_lt,j.isLt]
  have someBit : m.val≠0 := by
    obtain ⟨i,hit⟩:=single q rq
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (contacts i hit)
    have yes:=(digit j).mpr (eq ▸ hit)
    intro zero
    simp [zero] at yes
  refine ⟨q,rq,pq,m,someBit,?_,?_⟩
  · intro i
    simp only [mask,Nat.testBit_ofBits_lt _ _ i.isLt,decide_eq_true_eq,digit]
    constructor
    · intro e
      obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (contacts _ e)
      exact ⟨j,site_inj eq,eq ▸ e⟩
    · rintro ⟨j,eq,e⟩
      change h j=i at eq
      simpa only [eq] using e
  · intro j e
    obtain ⟨a,_,eq⟩:=Finset.mem_image.mp (contacts _ e)
    exact fill_ne_site (by omega) j (h a) eq.symm

end Op606Long

namespace Op606Long

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forced_8_9 {V : Type*} {G : SimpleGraph V} 
    {f : SimpleGraph.cycleGraph (8+0) ↪g G} {r : V} (T : Table (n:=8) (t:=0) f r) :
    ∃ z, G.Adj r z ∧ signature (n:=8) (t:=0) f z 9 := by
  by_contra! no
  have q11 (p : V) (rp : G.Adj r p) (ps : signature (n:=8) (t:=0) f p 11) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,3,4,5] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=8) (Q:=8) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact no q rq qs
    · exact T.ban (P:=16) (Q:=16) rq rq qs qs false (by simp) ![(.site 1),(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=17) rp rq ps qs false (by simp [pq]) ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=24) (Q:=24) rq rq qs qs false (by simp) ![(.site 1),(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=25) rp rq ps qs false (by simp [pq]) ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=33) rp rq ps qs false (by simp [pq]) ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=40) (Q:=40) rq rq qs qs false (by simp) ![(.site 2),(.site 1),(.site 0),(.site 7),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=41) rp rq ps qs false (by simp [pq]) ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=48) (Q:=48) rq rq qs qs false (by simp) ![(.site 2),(.site 1),(.site 0),(.site 7),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=49) rp rq ps qs false (by simp [pq]) ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=56) (Q:=56) rq rq qs qs false (by simp) ![(.site 2),(.site 1),(.site 0),(.site 7),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=57) rp rq ps qs false (by simp [pq]) ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
  have q13 (p : V) (rp : G.Adj r p) (ps : signature (n:=8) (t:=0) f p 13) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,3,4,5] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=8) (Q:=8) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact no q rq qs
    · exact T.ban (P:=16) (Q:=16) rq rq qs qs false (by simp) ![(.site 1),(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=17) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6)] (by decide) (.inl rfl)
    · exact T.ban (P:=24) (Q:=24) rq rq qs qs false (by simp) ![(.site 1),(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=25) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6)] (by decide) (.inl rfl)
    · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=33) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=40) (Q:=40) rq rq qs qs false (by simp) ![(.site 2),(.site 1),(.site 0),(.site 7),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=41) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=48) (Q:=48) rq rq qs qs false (by simp) ![(.site 2),(.site 1),(.site 0),(.site 7),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=49) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=56) (Q:=56) rq rq qs qs false (by simp) ![(.site 2),(.site 1),(.site 0),(.site 7),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=57) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
  have q15 (p : V) (rp : G.Adj r p) (ps : signature (n:=8) (t:=0) f p 15) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,1,3,4] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=2) (Q:=2) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=3) (Q:=3) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=8) (Q:=8) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact no q rq qs
    · exact T.ban (P:=10) (Q:=10) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact q11 q rq qs
    · exact T.ban (P:=16) (Q:=16) rq rq qs qs false (by simp) ![(.site 1),(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=17) rp rq ps qs false (by simp [pq]) ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=18) rp rq ps qs false (by simp [pq]) ![(.site 2),.left,(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),.right] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=19) rp rq ps qs false (by simp [pq]) ![(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=24) (Q:=24) rq rq qs qs false (by simp) ![(.site 1),(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=25) rp rq ps qs false (by simp [pq]) ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=26) rp rq ps qs false (by simp [pq]) ![(.site 2),.left,(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),.right] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=27) rp rq ps qs false (by simp [pq]) ![(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
  obtain ⟨p,rp⟩:=T.start
  obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,1,2,3] (by decide) p rp
  fin_cases m
  · exact nz rfl
  · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inl rfl)
  · exact T.ban (P:=2) (Q:=2) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),.left] (by decide) (.inl rfl)
  · exact T.ban (P:=3) (Q:=3) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inl rfl)
  · exact T.ban (P:=4) (Q:=4) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),(.site 2),.left] (by decide) (.inl rfl)
  · exact T.ban (P:=5) (Q:=5) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left,.robber] (by decide) (.inl rfl)
  · exact T.ban (P:=6) (Q:=6) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),(.site 2),.left] (by decide) (.inl rfl)
  · exact T.ban (P:=7) (Q:=7) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left,.robber] (by decide) (.inl rfl)
  · exact T.ban (P:=8) (Q:=8) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
  · exact no q rq qs
  · exact T.ban (P:=10) (Q:=10) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
  · exact q11 q rq qs
  · exact T.ban (P:=12) (Q:=12) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
  · exact q13 q rq qs
  · exact T.ban (P:=14) (Q:=14) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
  · exact q15 q rq qs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forced_8_33 {V : Type*} {G : SimpleGraph V} 
    {f : SimpleGraph.cycleGraph (8+0) ↪g G} {r : V} (T : Table (n:=8) (t:=0) f r) :
    ∃ z, G.Adj r z ∧ signature (n:=8) (t:=0) f z 33 := by
  by_contra! no
  have q97 (p : V) (rp : G.Adj r p) (ps : signature (n:=8) (t:=0) f p 97) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,1,2,5] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=2) (Q:=2) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=3) (Q:=3) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=4) (Q:=4) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),(.site 2),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=5) (Q:=5) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=6) (Q:=6) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),(.site 2),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=7) (Q:=7) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact no q rq qs
    · exact T.ban (P:=97) (Q:=34) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=97) (Q:=35) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=97) (Q:=36) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),.right,.robber,.left,(.site 0),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=97) (Q:=37) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),.right,.robber,.left,(.site 6),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=97) (Q:=38) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),.right,.robber,.left,(.site 0),(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=97) (Q:=39) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),.right,.robber,.left,(.site 6),(.site 7)] (by decide) (.inl rfl)
  have q161 (p : V) (rp : G.Adj r p) (ps : signature (n:=8) (t:=0) f p 161) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,1,2,5] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=2) (Q:=2) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=3) (Q:=3) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=4) (Q:=4) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),(.site 2),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=5) (Q:=5) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=6) (Q:=6) rq rq qs qs false (by simp) ![(.site 0),(.site 7),(.site 6),(.site 5),(.site 4),(.site 3),(.site 2),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=7) (Q:=7) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact no q rq qs
    · exact T.ban (P:=161) (Q:=34) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 7),(.site 6)] (by decide) (.inl rfl)
    · exact T.ban (P:=161) (Q:=35) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 7),(.site 6)] (by decide) (.inl rfl)
    · exact T.ban (P:=161) (Q:=36) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),.right,.robber,.left,(.site 7),(.site 6)] (by decide) (.inl rfl)
    · exact T.ban (P:=161) (Q:=37) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),.right,.robber,.left,(.site 7),(.site 6)] (by decide) (.inl rfl)
    · exact T.ban (P:=161) (Q:=38) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),.right,.robber,.left,(.site 7),(.site 6)] (by decide) (.inl rfl)
    · exact T.ban (P:=161) (Q:=39) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),.right,.robber,.left,(.site 7),(.site 6)] (by decide) (.inl rfl)
  have q225 (p : V) (rp : G.Adj r p) (ps : signature (n:=8) (t:=0) f p 225) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,1,5,6] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=2) (Q:=2) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=3) (Q:=3) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact no q rq qs
    · exact T.ban (P:=225) (Q:=34) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6)] (by decide) (.inl rfl)
    · exact T.ban (P:=225) (Q:=35) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6)] (by decide) (.inl rfl)
    · exact T.ban (P:=64) (Q:=64) rq rq qs qs false (by simp) ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),.left] (by decide) (.inl rfl)
    · exact T.ban (P:=65) (Q:=65) rq rq qs qs false (by simp) ![(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=225) (Q:=66) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=225) (Q:=67) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=96) (Q:=96) rq rq qs qs false (by simp) ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact q97 q rq qs
    · exact T.ban (P:=225) (Q:=98) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 7)] (by decide) (.inl rfl)
    · exact T.ban (P:=225) (Q:=99) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 7)] (by decide) (.inl rfl)
  obtain ⟨p,rp⟩:=T.start
  obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,5,6,7] (by decide) p rp
  fin_cases m
  · exact nz rfl
  · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inl rfl)
  · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left,.robber] (by decide) (.inl rfl)
  · exact no q rq qs
  · exact T.ban (P:=64) (Q:=64) rq rq qs qs false (by simp) ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),.left] (by decide) (.inl rfl)
  · exact T.ban (P:=65) (Q:=65) rq rq qs qs false (by simp) ![(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),.left,.robber] (by decide) (.inl rfl)
  · exact T.ban (P:=96) (Q:=96) rq rq qs qs false (by simp) ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left,.robber] (by decide) (.inl rfl)
  · exact q97 q rq qs
  · exact T.ban (P:=128) (Q:=128) rq rq qs qs false (by simp) ![(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),.left] (by decide) (.inl rfl)
  · exact T.ban (P:=129) (Q:=129) rq rq qs qs false (by simp) ![(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),.left] (by decide) (.inl rfl)
  · exact T.ban (P:=160) (Q:=160) rq rq qs qs false (by simp) ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left,.robber] (by decide) (.inl rfl)
  · exact q161 q rq qs
  · exact T.ban (P:=192) (Q:=192) rq rq qs qs false (by simp) ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),.left] (by decide) (.inl rfl)
  · exact T.ban (P:=193) (Q:=193) rq rq qs qs false (by simp) ![(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),.left,.robber] (by decide) (.inl rfl)
  · exact T.ban (P:=224) (Q:=224) rq rq qs qs false (by simp) ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left,.robber] (by decide) (.inl rfl)
  · exact q225 q rq qs


theorem impossible_8 {V : Type*} {G : SimpleGraph V} 
    {f : SimpleGraph.cycleGraph (8+0) ↪g G} {r : V} (T : Table (n:=8) (t:=0) f r) : False := by
  obtain ⟨p,rp,ps⟩:=forced_8_9 T
  obtain ⟨q,rq,qs⟩:=forced_8_33 T
  by_cases e : G.Adj p q

  · exact T.ban rp rq ps qs true (by simp [e]) ![(.site 1),(.site 2),(.site 3),.left,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
  · exact T.ban rp rq ps qs false (by simp [e]) ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 5),(.site 6)] (by decide) (.inl rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forced_9_9 {V : Type*} {G : SimpleGraph V} {t : Nat} 
    {f : SimpleGraph.cycleGraph (9+t) ↪g G} {r : V} (T : Table (n:=9) (t:=t) f r) :
    ∃ z, G.Adj r z ∧ signature (n:=9) (t:=t) f z 9 := by
  by_contra! no
  have q11 (p : V) (rp : G.Adj r p) (ps : signature (n:=9) (t:=t) f p 11) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,3,4,5] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=8) (Q:=8) rq rq qs qs false (by simp) ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact no q rq qs
    · exact T.ban (P:=16) (Q:=16) rq rq qs qs false (by simp) ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1)] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=11) (Q:=17) rp rq ps qs false (by simp [pq]) ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=24) (Q:=24) rq rq qs qs false (by simp) ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1)] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=11) (Q:=25) rp rq ps qs false (by simp [pq]) ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=11) (Q:=33) rp rq ps qs false (by simp [pq]) ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=40) (Q:=40) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=11) (Q:=41) rp rq ps qs false (by simp [pq]) ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=48) (Q:=48) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=11) (Q:=49) rp rq ps qs false (by simp [pq]) ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=56) (Q:=56) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=11) (Q:=57) rp rq ps qs false (by simp [pq]) ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
  have q13 (p : V) (rp : G.Adj r p) (ps : signature (n:=9) (t:=t) f p 13) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,3,4,5] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=8) (Q:=8) rq rq qs qs false (by simp) ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact no q rq qs
    · exact T.ban (P:=16) (Q:=16) rq rq qs qs false (by simp) ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1)] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=13) (Q:=17) rp rq ps qs false (by simp [pq]) ![(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=24) (Q:=24) rq rq qs qs false (by simp) ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1)] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=13) (Q:=25) rp rq ps qs false (by simp [pq]) ![(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=13) (Q:=33) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=40) (Q:=40) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=13) (Q:=41) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=48) (Q:=48) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=13) (Q:=49) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=56) (Q:=56) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=13) (Q:=57) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
  have q15 (p : V) (rp : G.Adj r p) (ps : signature (n:=9) (t:=t) f p 15) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,1,3,4] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=2) (Q:=2) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),.left] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=3) (Q:=3) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=8) (Q:=8) rq rq qs qs false (by simp) ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact no q rq qs
    · exact T.ban (P:=10) (Q:=10) rq rq qs qs false (by simp) ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact q11 q rq qs
    · exact T.ban (P:=16) (Q:=16) rq rq qs qs false (by simp) ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1)] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=15) (Q:=17) rp rq ps qs false (by simp [pq]) ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=15) (Q:=18) rp rq ps qs false (by simp [pq]) ![.right,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left,(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=15) (Q:=19) rp rq ps qs false (by simp [pq]) ![(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=24) (Q:=24) rq rq qs qs false (by simp) ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1)] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=15) (Q:=25) rp rq ps qs false (by simp [pq]) ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=15) (Q:=26) rp rq ps qs false (by simp [pq]) ![.right,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left,(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=15) (Q:=27) rp rq ps qs false (by simp [pq]) ![(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
  obtain ⟨p,rp⟩:=T.start
  obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,1,2,3] (by decide) p rp
  fin_cases m
  · exact nz rfl
  · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
  · exact T.ban (P:=2) (Q:=2) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),.left] (by decide) (.inr ⟨4,by decide,by decide⟩)
  · exact T.ban (P:=3) (Q:=3) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
  · exact T.ban (P:=4) (Q:=4) rq rq qs qs false (by simp) ![.left,(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
  · exact T.ban (P:=5) (Q:=5) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left,.robber] (by decide) (.inr ⟨4,by decide,by decide⟩)
  · exact T.ban (P:=6) (Q:=6) rq rq qs qs false (by simp) ![.left,(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
  · exact T.ban (P:=7) (Q:=7) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left,.robber] (by decide) (.inr ⟨4,by decide,by decide⟩)
  · exact T.ban (P:=8) (Q:=8) rq rq qs qs false (by simp) ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
  · exact no q rq qs
  · exact T.ban (P:=10) (Q:=10) rq rq qs qs false (by simp) ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
  · exact q11 q rq qs
  · exact T.ban (P:=12) (Q:=12) rq rq qs qs false (by simp) ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
  · exact q13 q rq qs
  · exact T.ban (P:=14) (Q:=14) rq rq qs qs false (by simp) ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
  · exact q15 q rq qs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forced_9_33 {V : Type*} {G : SimpleGraph V} {t : Nat} 
    {f : SimpleGraph.cycleGraph (9+t) ↪g G} {r : V} (T : Table (n:=9) (t:=t) f r) :
    ∃ z, G.Adj r z ∧ signature (n:=9) (t:=t) f z 33 := by
  by_contra! no
  have q17 (p : V) (rp : G.Adj r p) (ps : signature (n:=9) (t:=t) f p 17) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,5,6,7] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact no q rq qs
    · exact T.ban (P:=64) (Q:=64) rq rq qs qs false (by simp) ![.robber,.left,(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=17) (Q:=65) rp rq ps qs false (by simp [pq]) ![(.site 2),(.site 3),(.site 4),.left,.robber,.right,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=96) (Q:=96) rq rq qs qs false (by simp) ![.robber,.left,(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=17) (Q:=97) rp rq ps qs false (by simp [pq]) ![(.site 2),(.site 3),(.site 4),.left,.robber,.right,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=128) (Q:=128) rq rq qs qs false (by simp) ![.robber,.left,(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3),(.site 4)] (by decide) (.inr ⟨2,by decide,by decide⟩)
    · exact T.ban (P:=17) (Q:=129) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber,.right,(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=160) (Q:=160) rq rq qs qs false (by simp) ![.robber,.left,(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3),(.site 4)] (by decide) (.inr ⟨2,by decide,by decide⟩)
    · exact T.ban (P:=17) (Q:=161) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber,.right,(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=192) (Q:=192) rq rq qs qs false (by simp) ![.robber,.left,(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3),(.site 4)] (by decide) (.inr ⟨2,by decide,by decide⟩)
    · exact T.ban (P:=17) (Q:=193) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber,.right,(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=224) (Q:=224) rq rq qs qs false (by simp) ![.robber,.left,(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3),(.site 4)] (by decide) (.inr ⟨2,by decide,by decide⟩)
    · exact T.ban (P:=17) (Q:=225) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber,.right,(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
  have q49 (p : V) (rp : G.Adj r p) (ps : signature (n:=9) (t:=t) f p 49) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,5,6,7] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact no q rq qs
    · exact T.ban (P:=64) (Q:=64) rq rq qs qs false (by simp) ![.robber,.left,(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=49) (Q:=65) rp rq ps qs false (by simp [pq]) ![(.site 2),(.site 3),(.site 4),.left,.robber,.right,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=96) (Q:=96) rq rq qs qs false (by simp) ![.robber,.left,(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=49) (Q:=97) rp rq ps qs false (by simp [pq]) ![(.site 2),(.site 3),(.site 4),.left,.robber,.right,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=128) (Q:=128) rq rq qs qs false (by simp) ![.robber,.left,(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3),(.site 4)] (by decide) (.inr ⟨2,by decide,by decide⟩)
    · exact T.ban (P:=49) (Q:=129) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber,.right,(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=160) (Q:=160) rq rq qs qs false (by simp) ![.robber,.left,(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3),(.site 4)] (by decide) (.inr ⟨2,by decide,by decide⟩)
    · exact T.ban (P:=49) (Q:=161) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber,.right,(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=192) (Q:=192) rq rq qs qs false (by simp) ![.robber,.left,(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3),(.site 4)] (by decide) (.inr ⟨2,by decide,by decide⟩)
    · exact T.ban (P:=49) (Q:=193) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber,.right,(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=224) (Q:=224) rq rq qs qs false (by simp) ![.robber,.left,(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3),(.site 4)] (by decide) (.inr ⟨2,by decide,by decide⟩)
    · exact T.ban (P:=49) (Q:=225) rp rq ps qs false (by simp [pq]) ![(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber,.right,(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
  have q65 (p : V) (rp : G.Adj r p) (ps : signature (n:=9) (t:=t) f p 65) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,1,2,5] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=2) (Q:=2) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),.left] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=3) (Q:=3) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=4) (Q:=4) rq rq qs qs false (by simp) ![.left,(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.ban (P:=5) (Q:=5) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left,.robber] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=6) (Q:=6) rq rq qs qs false (by simp) ![.left,(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.ban (P:=7) (Q:=7) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left,.robber] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact no q rq qs
    · exact T.ban (P:=65) (Q:=34) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=65) (Q:=35) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=65) (Q:=36) rp rq ps qs false (by simp [pq]) ![(.site 7),(.site 8),(.site 0),.left,.robber,.right,(.site 5),(.site 4),(.site 3)] (by decide) (.inr ⟨0,by decide,by decide⟩)
    · exact T.ban (P:=65) (Q:=37) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=65) (Q:=38) rp rq ps qs false (by simp [pq]) ![(.site 7),(.site 8),(.site 0),.left,.robber,.right,(.site 5),(.site 4),(.site 3)] (by decide) (.inr ⟨0,by decide,by decide⟩)
    · exact T.ban (P:=65) (Q:=39) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
  have q81 (p : V) (rp : G.Adj r p) (ps : signature (n:=9) (t:=t) f p 81) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,1,4,5] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=2) (Q:=2) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),.left] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=3) (Q:=3) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=16) (Q:=16) rq rq qs qs false (by simp) ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1)] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact q17 q rq qs
    · exact T.ban (P:=81) (Q:=18) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=81) (Q:=19) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact no q rq qs
    · exact T.ban (P:=81) (Q:=34) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=81) (Q:=35) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=48) (Q:=48) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact q49 q rq qs
    · exact T.ban (P:=81) (Q:=50) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=81) (Q:=51) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
  have q97 (p : V) (rp : G.Adj r p) (ps : signature (n:=9) (t:=t) f p 97) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,1,2,5] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=2) (Q:=2) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),.left] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=3) (Q:=3) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=4) (Q:=4) rq rq qs qs false (by simp) ![.left,(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.ban (P:=5) (Q:=5) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left,.robber] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=6) (Q:=6) rq rq qs qs false (by simp) ![.left,(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.ban (P:=7) (Q:=7) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left,.robber] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact no q rq qs
    · exact T.ban (P:=97) (Q:=34) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=97) (Q:=35) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=97) (Q:=36) rp rq ps qs false (by simp [pq]) ![(.site 7),(.site 8),(.site 0),.left,.robber,.right,(.site 2),(.site 3),(.site 4)] (by decide) (.inr ⟨0,by decide,by decide⟩)
    · exact T.ban (P:=97) (Q:=37) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=97) (Q:=38) rp rq ps qs false (by simp [pq]) ![(.site 7),(.site 8),(.site 0),.left,.robber,.right,(.site 2),(.site 3),(.site 4)] (by decide) (.inr ⟨0,by decide,by decide⟩)
    · exact T.ban (P:=97) (Q:=39) rp rq ps qs false (by simp [pq]) ![(.site 4),(.site 3),(.site 2),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
  have q113 (p : V) (rp : G.Adj r p) (ps : signature (n:=9) (t:=t) f p 113) : False := by
    obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,1,4,5] (by decide) p rp
    fin_cases m
    · exact nz rfl
    · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=2) (Q:=2) rq rq qs qs false (by simp) ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),.left] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=3) (Q:=3) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact T.ban (P:=16) (Q:=16) rq rq qs qs false (by simp) ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1)] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact q17 q rq qs
    · exact T.ban (P:=113) (Q:=18) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=113) (Q:=19) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact no q rq qs
    · exact T.ban (P:=113) (Q:=34) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=113) (Q:=35) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=48) (Q:=48) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact q49 q rq qs
    · exact T.ban (P:=113) (Q:=50) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
    · exact T.ban (P:=113) (Q:=51) rp rq ps qs false (by simp [pq]) ![(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
  obtain ⟨p,rp⟩:=T.start
  obtain ⟨q,rq,pq,m,nz,qs⟩:=T.query ![0,4,5,6] (by decide) p rp
  fin_cases m
  · exact nz rfl
  · exact T.ban (P:=1) (Q:=1) rq rq qs qs false (by simp) ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)
  · exact T.ban (P:=16) (Q:=16) rq rq qs qs false (by simp) ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1)] (by decide) (.inr ⟨5,by decide,by decide⟩)
  · exact q17 q rq qs
  · exact T.ban (P:=32) (Q:=32) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
  · exact no q rq qs
  · exact T.ban (P:=48) (Q:=48) rq rq qs qs false (by simp) ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)
  · exact q49 q rq qs
  · exact T.ban (P:=64) (Q:=64) rq rq qs qs false (by simp) ![.robber,.left,(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3)] (by decide) (.inr ⟨3,by decide,by decide⟩)
  · exact q65 q rq qs
  · exact T.ban (P:=80) (Q:=80) rq rq qs qs false (by simp) ![.robber,.left,(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3)] (by decide) (.inr ⟨3,by decide,by decide⟩)
  · exact q81 q rq qs
  · exact T.ban (P:=96) (Q:=96) rq rq qs qs false (by simp) ![.robber,.left,(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3)] (by decide) (.inr ⟨3,by decide,by decide⟩)
  · exact q97 q rq qs
  · exact T.ban (P:=112) (Q:=112) rq rq qs qs false (by simp) ![.robber,.left,(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3)] (by decide) (.inr ⟨3,by decide,by decide⟩)
  · exact q113 q rq qs


theorem impossible_9 {V : Type*} {G : SimpleGraph V} {t : Nat} 
    {f : SimpleGraph.cycleGraph (9+t) ↪g G} {r : V} (T : Table (n:=9) (t:=t) f r) : False := by
  obtain ⟨p,rp,ps⟩:=forced_9_9 T
  obtain ⟨q,rq,qs⟩:=forced_9_33 T
  by_cases e : G.Adj p q

  · exact T.ban rp rq ps qs true (by simp [e]) ![(.site 1),(.site 2),(.site 3),.left,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)
  · exact T.ban rp rq ps qs false (by simp [e]) ![(.site 2),(.site 3),.left,.robber,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)

end Op606Long

theorem pk_free_hole_singleton_deep_robber_of_length_at_least_eight {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) {k : Nat} [NeZero k] (hk : 8≤k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) :
    CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  by_contra lose
  by_cases small : k=8
  · subst k
    exact Op606Long.impossible_8 (Op606Long.table_of_loss (n:=8) (t:=0) (by decide) hp hc f r far single lose)
  · obtain ⟨t,rfl⟩ : ∃ t, k=9+t := ⟨k-9,by omega⟩
    exact Op606Long.impossible_9 (Op606Long.table_of_loss (n:=9) (t:=t) (by decide) hp hc f r far single lose)
