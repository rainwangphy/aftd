import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleDominatedRegionLossExitOnAnyFourSites
import AFTD.Kb.Tcs.PkFreeHoleFourSiteGateComplete
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeHoleMaximumGapGuardHandoff
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# pk_free_hole_dominated_region_loss_requires_pure_three_step_gate

Topic: graphs   Node: 2ddc7439ecf5

Provenance: helper lemma. Structural lemma for OP-606, arXiv:2610.36290, Conjecture 1.1. Failing a spare-cop walk to a dominator produces a boundary gate with contacts in four consecutive sites. Such a gate is complete to the region. Use it in the four-site deployment. For a new gate choose its incident far vertex as a common neighbor with the old gate. The narrow intermediate masks remain complete to the region. Rotate and subdivide the complementary arc.

Fix an induced k-cycle in a connected graph without an induced path on k vertices, where k is at least six. Let R be a preconnected set of vertices outside and nonadjacent to the cycle. Every vertex outside R adjacent to R touches the cycle, and some vertex dominates R. Suppose cops on sites 3 through k−1 lose against a robber in R. For every site b there is a vertex outside R adjacent to every member of R whose entire cycle neighborhood consists of b and the site three steps forward from b.
-/

namespace Op606Dominated
open Op606Long

theorem partition {n t : Nat} (hn : 0<n) (i : Fin (n+t)) :
    (∃ j : Fin n, site t j=i) ∨ ∃ j : Fin t, fill n j=i := by
  have hi:=i.isLt
  by_cases small : i.val+1<n
  · left
    exact ⟨⟨i.val,by omega⟩,Fin.ext (by simp [site,show i.val+1≠n by omega])⟩
  by_cases big : i.val+1=n+t
  · left
    exact ⟨⟨n-1,by omega⟩,Fin.ext (by simp only [site,show n-1+1=n by omega,if_true]; omega)⟩
  · right
    exact ⟨⟨i.val-(n-1),by omega⟩,Fin.ext (by dsimp [fill]; omega)⟩

theorem start {V : Type*} (G : SimpleGraph V) {k : Nat} [NeZero k] (hk : 6≤k)
    (hc : G.Connected) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (R : Set V)
    (conn : (G.induce R).Preconnected) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (dom : ∃ a, ∀ x∈R, a=x ∨ G.Adj a x) (r : V) (hr : r∈R)
    (lose : ¬CopsCanWinFrom G (k-3) (Op606Rotation.block f) r) :
    ∃ p, (∃ i, G.Adj p (f i)) ∧ ∀ x∈R, G.Adj p x := by
  classical
  by_contra! no
  obtain ⟨a,ha⟩:=dom
  let zero : Fin (k-3):=⟨0,by omega⟩
  apply lose
  apply Op606Rotation.walk_spare hc (Op606Rotation.block f) zero R a _ ha r hr
  intro x hx y xy outside
  by_contra! missing
  have hit:=boundary y outside ⟨x,hx,xy⟩
  have narrow (j : Fin k) (e : G.Adj y (f j)) : j.val≤3 := by
    by_contra! high
    let cop : Fin (k-3) := ⟨j.val-3,by have:=j.isLt; omega⟩
    have ne : cop≠zero := by intro eq; have z:=congrArg Fin.val eq; change j.val-3=0 at z; omega
    have loc : Op606Rotation.block f cop=f j := congrArg f (Fin.ext (by change j.val-3+3=j.val; omega))
    exact (missing cop ne).2 (loc ▸ e.symm)
  have full:=pk_free_hole_four_site_gate_complete G (by omega) hp f R conn far y
    (fun j eq => (far x hx j).2 (eq ▸ xy)) hit (fun j e => by have:=narrow j e; omega) ⟨x,hx,xy.symm⟩
  obtain ⟨z,hz,fail⟩:=no y hit
  exact fail (full z hz)

def Gate {V : Type*} (G : SimpleGraph V) (R : Set V) (p : V) :=
  p∉R ∧ ∃ x∈R, G.Adj x p

structure Table {V : Type*} {G : SimpleGraph V} {n t : Nat}
    (f : SimpleGraph.cycleGraph (n+t) ↪g G) (R : Set V) : Prop where
  large : 6≤n
  free : IsPkFree G (n+t)
  far : ∀ x∈R, ∀ i, ¬G.Adj x (f i)
  start : ∃ p, (∃ i, G.Adj p (f i)) ∧ ∀ x∈R, G.Adj p x
  touch : ∀ p, Gate G R p → ∃ i, G.Adj p (f i)
  narrow : ∀ p m, Gate G R p → signature (n:=n) (t:=t) f p m →
    (∀ i : Fin n, m.testBit i.val=true → i.val≤3) → ∀ x∈R, G.Adj p x
  query : ∀ h : Fin 4 → Fin n, Function.Injective h → ∀ p,
    (∃ i, G.Adj p (f i)) → (∀ x∈R, G.Adj p x) →
    ∃ q, Gate G R q ∧ ¬G.Adj p q ∧ ∃ m : Fin 16, m.val≠0 ∧ signature (n:=n) (t:=t) f q (mask h m)

theorem Table.ban {V : Type*} {G : SimpleGraph V} {n t : Nat}
    {f : SimpleGraph.cycleGraph (n+t) ↪g G} {R : Set V} (T : Table (n:=n) (t:=t) f R)
    {p q : V} (rp : ∀ x∈R, G.Adj p x) (rq : Gate G R q) {P Q : Nat}
    (ps : signature (n:=n) (t:=t) f p P) (qs : signature (n:=n) (t:=t) f q Q)
    (pq : ¬G.Adj p q) (w : Fin n → Label n)
    (path : ∀ i j, edge P Q false (w i) (w j)=true ↔ Op606StretchedPath.consecutive i.val j.val)
    (ends : t=0 ∨ ∃ c, c+1<n ∧ ∀ i, (pen (w i)=true ↔ i.val=c) ∧ (last (w i)=true ↔ i.val=c+1)) : False := by
  obtain ⟨x,hx,xq⟩:=rq.2
  exact certificate (by have:=T.large; omega) T.free f x p q (T.far x hx) (rp x hx).symm xq ps qs
    (show G.Adj p q ↔ false=true by simp [pq]) w path ends

theorem Table.single {V : Type*} {G : SimpleGraph V} {n t : Nat}
    {f : SimpleGraph.cycleGraph (n+t) ↪g G} {R : Set V} (T : Table (n:=n) (t:=t) f R)
    {q : V} (rq : Gate G R q) {Q : Nat} (qs : signature (n:=n) (t:=t) f q Q) (w : Fin n → Label n)
    (path : ∀ i j, edge Q Q false (w i) (w j)=true ↔ Op606StretchedPath.consecutive i.val j.val)
    (ends : t=0 ∨ ∃ c, c+1<n ∧ ∀ i, (pen (w i)=true ↔ i.val=c) ∧ (last (w i)=true ↔ i.val=c+1)) : False := by
  obtain ⟨x,hx,xq⟩:=rq.2
  exact certificate (by have:=T.large; omega) T.free f x q q (T.far x hx) xq xq qs qs
    (show G.Adj q q ↔ false=true by simp) w path ends

theorem extract {V : Type*} {G : SimpleGraph V} {n t : Nat} [NeZero (n+t)] (hn : 6≤n)
    (hc : G.Connected) (hp : IsPkFree G (n+t)) (f : SimpleGraph.cycleGraph (n+t) ↪g G) (R : Set V)
    (conn : (G.induce R).Preconnected) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (dom : ∃ a, ∀ x∈R, a=x ∨ G.Adj a x) (r : V) (hr : r∈R)
    (lose : ¬CopsCanWinFrom G (n+t-3) (Op606Rotation.block f) r) : Table (n:=n) (t:=t) f R := by
  classical
  refine ⟨hn,hp,fun x hx i => (far x hx i).2,start G (by omega) hc hp f R conn far boundary dom r hr lose,
    fun p hp => boundary p hp.1 hp.2,?_,?_⟩
  · intro p m gate sig small
    obtain ⟨x,hx,e⟩:=gate.2
    apply pk_free_hole_four_site_gate_complete G (by omega) hp f R conn far p
      (fun j eq => (far x hx j).2 (eq ▸ e)) (boundary p gate.1 gate.2) _ ⟨x,hx,e.symm⟩
    intro i hit
    rcases partition (n:=n) (t:=t) (by omega) i with ⟨j,rfl⟩|⟨j,rfl⟩
    · have low:=small j ((sig.1 j).mp hit)
      simpa only [site,if_neg (show j.val+1≠n by omega)] using (show j.val<4 by omega)
    · exact (sig.2 j hit).elim
  · intro h inj p hit full
    let S := Finset.univ.image (fun j : Fin 4 => site t (h j))
    have size : S.card=4 := by
      have one : Function.Injective (fun j : Fin 4 => site t (h j)) := site_inj.comp inj
      exact (Finset.card_image_of_injective Finset.univ one).trans (by decide)
    obtain ⟨q,out,meet,_,pq,contact,contacts⟩:=pk_free_hole_dominated_region_loss_exit_on_any_four_sites G (by omega)
      hp f R far boundary r hr lose S size p hit (fun x hx => .inr (full x hx))
    let m : Fin 16 := ⟨Nat.ofBits (fun j : Fin 4 => decide (G.Adj q (f (site t (h j))))),Nat.ofBits_lt_two_pow _⟩
    have digit (j : Fin 4) : m.val.testBit j.val=true ↔ G.Adj q (f (site t (h j))) := by
      simp [m,Nat.testBit_ofBits_lt,j.isLt]
    have someBit : m.val≠0 := by
      obtain ⟨i,hit⟩:=contact
      obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (contacts i hit)
      have yes:=(digit j).mpr (eq ▸ hit)
      intro zero
      simp [zero] at yes
    refine ⟨q,⟨out,meet⟩,pq,m,someBit,?_,?_⟩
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

end Op606Dominated

namespace Op606Dominated
open Op606Long

set_option maxHeartbeats 3000000 in
theorem force6 {V : Type*} {G : SimpleGraph V} 
    {f : SimpleGraph.cycleGraph (6+0) ↪g G} {R : Set V} (T : Table (n:=6) (t:=0) f R) :
    ∃ z, Gate G R z ∧ signature (n:=6) (t:=0) f z 9 := by
  by_contra! no
  have q11 (p : V) (gp : Gate G R p) (ps : signature (n:=6) (t:=0) f p 11) : False := by
    have full:=T.narrow p 11 gp ps (by decide)
    have hit:=T.touch p gp
    obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,3,4,5] (by decide) p hit full
    fin_cases m
    · exact nz rfl
    · exact T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=8) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact no q gq qs
    · exact T.single (Q:=16) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=17) gq qs ![(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.single (Q:=24) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=25) full gq ps qs pq ![(.site 1),.left,.robber,.right,(.site 4),(.site 5)] (by decide) (.inl rfl)
    · exact T.single (Q:=32) gq qs ![(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=33) gq qs ![(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=40) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=41) full gq ps qs pq ![(.site 1),.left,.robber,.right,(.site 5),(.site 4)] (by decide) (.inl rfl)
    · exact T.single (Q:=48) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=49) gq qs ![(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.single (Q:=56) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=57) full gq ps qs pq ![(.site 2),(.site 1),.left,.robber,.right,(.site 4)] (by decide) (.inl rfl)
  have q13 (p : V) (gp : Gate G R p) (ps : signature (n:=6) (t:=0) f p 13) : False := by
    have full:=T.narrow p 13 gp ps (by decide)
    have hit:=T.touch p gp
    obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,3,4,5] (by decide) p hit full
    fin_cases m
    · exact nz rfl
    · exact T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=8) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact no q gq qs
    · exact T.single (Q:=16) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=17) gq qs ![(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.single (Q:=24) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=25) full gq ps qs pq ![(.site 1),(.site 2),.left,.robber,.right,(.site 4)] (by decide) (.inl rfl)
    · exact T.single (Q:=32) gq qs ![(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=33) gq qs ![(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=40) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=41) full gq ps qs pq ![(.site 1),(.site 2),.left,.robber,.right,(.site 5)] (by decide) (.inl rfl)
    · exact T.single (Q:=48) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=49) gq qs ![(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.single (Q:=56) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=57) full gq ps qs pq ![(.site 1),(.site 2),.left,.robber,.right,(.site 4)] (by decide) (.inl rfl)
  have q15 (p : V) (gp : Gate G R p) (ps : signature (n:=6) (t:=0) f p 15) : False := by
    have full:=T.narrow p 15 gp ps (by decide)
    have hit:=T.touch p gp
    obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,1,3,4] (by decide) p hit full
    fin_cases m
    · exact nz rfl
    · exact T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=2) gq qs ![(.site 3),(.site 4),(.site 5),(.site 0),(.site 1),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=3) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=8) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact no q gq qs
    · exact T.single (Q:=10) gq qs ![(.site 0),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact q11 q gq qs
    · exact T.single (Q:=16) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=17) gq qs ![(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=18) full gq ps qs pq ![(.site 2),.left,(.site 0),(.site 5),(.site 4),.right] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=19) full gq ps qs pq ![(.site 2),.left,.robber,.right,(.site 4),(.site 5)] (by decide) (.inl rfl)
    · exact T.single (Q:=24) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=25) full gq ps qs pq ![(.site 1),.left,.robber,.right,(.site 4),(.site 5)] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=26) full gq ps qs pq ![(.site 2),.left,(.site 0),(.site 5),(.site 4),.right] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=27) full gq ps qs pq ![(.site 2),.left,.robber,.right,(.site 4),(.site 5)] (by decide) (.inl rfl)
  obtain ⟨p,hit,full⟩:=T.start
  obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,1,2,3] (by decide) p hit full
  fin_cases m
  · exact nz rfl
  · exact T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 0),.left] (by decide) (.inl rfl)
  · exact T.single (Q:=2) gq qs ![(.site 3),(.site 4),(.site 5),(.site 0),(.site 1),.left] (by decide) (.inl rfl)
  · exact T.single (Q:=3) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 0),.left] (by decide) (.inl rfl)
  · exact T.single (Q:=4) gq qs ![(.site 0),(.site 5),(.site 4),(.site 3),(.site 2),.left] (by decide) (.inl rfl)
  · exact T.single (Q:=5) gq qs ![(.site 3),(.site 4),(.site 5),(.site 0),.left,.robber] (by decide) (.inl rfl)
  · exact T.single (Q:=6) gq qs ![(.site 0),(.site 5),(.site 4),(.site 3),(.site 2),.left] (by decide) (.inl rfl)
  · exact T.single (Q:=7) gq qs ![(.site 3),(.site 4),(.site 5),(.site 0),.left,.robber] (by decide) (.inl rfl)
  · exact T.single (Q:=8) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),.left,.robber] (by decide) (.inl rfl)
  · exact no q gq qs
  · exact T.single (Q:=10) gq qs ![(.site 0),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
  · exact q11 q gq qs
  · exact T.single (Q:=12) gq qs ![(.site 0),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
  · exact q13 q gq qs
  · exact T.single (Q:=14) gq qs ![(.site 0),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
  · exact q15 q gq qs

set_option maxHeartbeats 3000000 in
theorem force7 {V : Type*} {G : SimpleGraph V} 
    {f : SimpleGraph.cycleGraph (7+0) ↪g G} {R : Set V} (T : Table (n:=7) (t:=0) f R) :
    ∃ z, Gate G R z ∧ signature (n:=7) (t:=0) f z 9 := by
  by_contra! no
  have q11 (p : V) (gp : Gate G R p) (ps : signature (n:=7) (t:=0) f p 11) : False := by
    have full:=T.narrow p 11 gp ps (by decide)
    have hit:=T.touch p gp
    obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,3,4,5] (by decide) p hit full
    fin_cases m
    · exact nz rfl
    · exact T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=8) gq qs ![(.site 0),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact no q gq qs
    · exact T.single (Q:=16) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=17) full gq ps qs pq ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6)] (by decide) (.inl rfl)
    · exact T.single (Q:=24) gq qs ![(.site 1),(.site 0),(.site 6),(.site 5),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=25) full gq ps qs pq ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6)] (by decide) (.inl rfl)
    · exact T.single (Q:=32) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=33) gq qs ![(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.single (Q:=40) gq qs ![(.site 2),(.site 1),(.site 0),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=41) full gq ps qs pq ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 4)] (by decide) (.inl rfl)
    · exact T.single (Q:=48) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=49) full gq ps qs pq ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6)] (by decide) (.inl rfl)
    · exact T.single (Q:=56) gq qs ![(.site 2),(.site 1),(.site 0),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=11) (Q:=57) full gq ps qs pq ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6)] (by decide) (.inl rfl)
  have q13 (p : V) (gp : Gate G R p) (ps : signature (n:=7) (t:=0) f p 13) : False := by
    have full:=T.narrow p 13 gp ps (by decide)
    have hit:=T.touch p gp
    obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,3,4,5] (by decide) p hit full
    fin_cases m
    · exact nz rfl
    · exact T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=8) gq qs ![(.site 0),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact no q gq qs
    · exact T.single (Q:=16) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=17) full gq ps qs pq ![(.site 1),(.site 2),.left,.robber,.right,(.site 4),(.site 5)] (by decide) (.inl rfl)
    · exact T.single (Q:=24) gq qs ![(.site 1),(.site 0),(.site 6),(.site 5),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=25) full gq ps qs pq ![(.site 1),(.site 2),.left,.robber,.right,(.site 4),(.site 5)] (by decide) (.inl rfl)
    · exact T.single (Q:=32) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=33) gq qs ![(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.single (Q:=40) gq qs ![(.site 2),(.site 1),(.site 0),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=41) full gq ps qs pq ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 4)] (by decide) (.inl rfl)
    · exact T.single (Q:=48) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=49) full gq ps qs pq ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6)] (by decide) (.inl rfl)
    · exact T.single (Q:=56) gq qs ![(.site 2),(.site 1),(.site 0),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=13) (Q:=57) full gq ps qs pq ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6)] (by decide) (.inl rfl)
  have q15 (p : V) (gp : Gate G R p) (ps : signature (n:=7) (t:=0) f p 15) : False := by
    have full:=T.narrow p 15 gp ps (by decide)
    have hit:=T.touch p gp
    obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,1,3,4] (by decide) p hit full
    fin_cases m
    · exact nz rfl
    · exact T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=2) gq qs ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 0),(.site 1),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=3) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 0),.left] (by decide) (.inl rfl)
    · exact T.single (Q:=8) gq qs ![(.site 0),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact no q gq qs
    · exact T.single (Q:=10) gq qs ![(.site 0),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
    · exact q11 q gq qs
    · exact T.single (Q:=16) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=17) full gq ps qs pq ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6)] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=18) full gq ps qs pq ![(.site 2),.left,(.site 0),(.site 6),(.site 5),(.site 4),.right] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=19) full gq ps qs pq ![(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6)] (by decide) (.inl rfl)
    · exact T.single (Q:=24) gq qs ![(.site 1),(.site 0),(.site 6),(.site 5),(.site 4),.left,.robber] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=25) full gq ps qs pq ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6)] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=26) full gq ps qs pq ![(.site 2),.left,(.site 0),(.site 6),(.site 5),(.site 4),.right] (by decide) (.inl rfl)
    · exact T.ban (P:=15) (Q:=27) full gq ps qs pq ![(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6)] (by decide) (.inl rfl)
  obtain ⟨p,hit,full⟩:=T.start
  obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,1,2,3] (by decide) p hit full
  fin_cases m
  · exact nz rfl
  · exact T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 0),.left] (by decide) (.inl rfl)
  · exact T.single (Q:=2) gq qs ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 0),(.site 1),.left] (by decide) (.inl rfl)
  · exact T.single (Q:=3) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 0),.left] (by decide) (.inl rfl)
  · exact T.single (Q:=4) gq qs ![(.site 0),(.site 6),(.site 5),(.site 4),(.site 3),(.site 2),.left] (by decide) (.inl rfl)
  · exact T.single (Q:=5) gq qs ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 0),.left,.robber] (by decide) (.inl rfl)
  · exact T.single (Q:=6) gq qs ![(.site 0),(.site 6),(.site 5),(.site 4),(.site 3),(.site 2),.left] (by decide) (.inl rfl)
  · exact T.single (Q:=7) gq qs ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 0),.left,.robber] (by decide) (.inl rfl)
  · exact T.single (Q:=8) gq qs ![(.site 0),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
  · exact no q gq qs
  · exact T.single (Q:=10) gq qs ![(.site 0),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
  · exact q11 q gq qs
  · exact T.single (Q:=12) gq qs ![(.site 0),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
  · exact q13 q gq qs
  · exact T.single (Q:=14) gq qs ![(.site 0),(.site 6),(.site 5),(.site 4),(.site 3),.left,.robber] (by decide) (.inl rfl)
  · exact q15 q gq qs

set_option maxHeartbeats 3000000 in
theorem force8 {V : Type*} {G : SimpleGraph V} {t : Nat}
    {f : SimpleGraph.cycleGraph (8+t) ↪g G} {R : Set V} (T : Table (n:=8) (t:=t) f R) :
    ∃ z, Gate G R z ∧ signature (n:=8) (t:=t) f z 9 := by
  by_contra! no
  have q11 (p : V) (gp : Gate G R p) (ps : signature (n:=8) (t:=t) f p 11) : False := by
    have full:=T.narrow p 11 gp ps (by decide)
    have hit:=T.touch p gp
    obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,3,4,5] (by decide) p hit full
    fin_cases m
    · exact nz rfl
    · exact T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.single (Q:=8) gq qs ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0)] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact no q gq qs
    · exact T.single (Q:=16) gq qs ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),(.site 1)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=11) (Q:=17) full gq ps qs pq ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.single (Q:=24) gq qs ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),(.site 1)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=11) (Q:=25) full gq ps qs pq ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.single (Q:=32) gq qs ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=11) (Q:=33) full gq ps qs pq ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.single (Q:=40) gq qs ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=11) (Q:=41) full gq ps qs pq ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.single (Q:=48) gq qs ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=11) (Q:=49) full gq ps qs pq ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.single (Q:=56) gq qs ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=11) (Q:=57) full gq ps qs pq ![(.site 2),(.site 1),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
  have q13 (p : V) (gp : Gate G R p) (ps : signature (n:=8) (t:=t) f p 13) : False := by
    have full:=T.narrow p 13 gp ps (by decide)
    have hit:=T.touch p gp
    obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,3,4,5] (by decide) p hit full
    fin_cases m
    · exact nz rfl
    · exact T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.single (Q:=8) gq qs ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0)] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact no q gq qs
    · exact T.single (Q:=16) gq qs ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),(.site 1)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=13) (Q:=17) full gq ps qs pq ![(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.single (Q:=24) gq qs ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),(.site 1)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=13) (Q:=25) full gq ps qs pq ![(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.single (Q:=32) gq qs ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=13) (Q:=33) full gq ps qs pq ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.single (Q:=40) gq qs ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=13) (Q:=41) full gq ps qs pq ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.single (Q:=48) gq qs ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=13) (Q:=49) full gq ps qs pq ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.single (Q:=56) gq qs ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=13) (Q:=57) full gq ps qs pq ![(.site 1),(.site 2),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
  have q15 (p : V) (gp : Gate G R p) (ps : signature (n:=8) (t:=t) f p 15) : False := by
    have full:=T.narrow p 15 gp ps (by decide)
    have hit:=T.touch p gp
    obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,1,3,4] (by decide) p hit full
    fin_cases m
    · exact nz rfl
    · exact T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.single (Q:=2) gq qs ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),.left] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.single (Q:=3) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.single (Q:=8) gq qs ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0)] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact no q gq qs
    · exact T.single (Q:=10) gq qs ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0)] (by decide) (.inr ⟨5,by decide,by decide⟩)
    · exact q11 q gq qs
    · exact T.single (Q:=16) gq qs ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),(.site 1)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=15) (Q:=17) full gq ps qs pq ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.ban (P:=15) (Q:=18) full gq ps qs pq ![.right,(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left,(.site 2)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=15) (Q:=19) full gq ps qs pq ![(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.single (Q:=24) gq qs ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),(.site 1)] (by decide) (.inr ⟨4,by decide,by decide⟩)
    · exact T.ban (P:=15) (Q:=25) full gq ps qs pq ![(.site 1),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
    · exact T.ban (P:=15) (Q:=26) full gq ps qs pq ![.right,(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left,(.site 2)] (by decide) (.inr ⟨3,by decide,by decide⟩)
    · exact T.ban (P:=15) (Q:=27) full gq ps qs pq ![(.site 2),.left,.robber,.right,(.site 4),(.site 5),(.site 6),(.site 7)] (by decide) (.inr ⟨6,by decide,by decide⟩)
  obtain ⟨p,hit,full⟩:=T.start
  obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,1,2,3] (by decide) p hit full
  fin_cases m
  · exact nz rfl
  · exact T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inr ⟨4,by decide,by decide⟩)
  · exact T.single (Q:=2) gq qs ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),(.site 1),.left] (by decide) (.inr ⟨3,by decide,by decide⟩)
  · exact T.single (Q:=3) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left] (by decide) (.inr ⟨4,by decide,by decide⟩)
  · exact T.single (Q:=4) gq qs ![.left,(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0)] (by decide) (.inr ⟨5,by decide,by decide⟩)
  · exact T.single (Q:=5) gq qs ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left,.robber] (by decide) (.inr ⟨3,by decide,by decide⟩)
  · exact T.single (Q:=6) gq qs ![.left,(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0)] (by decide) (.inr ⟨5,by decide,by decide⟩)
  · exact T.single (Q:=7) gq qs ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0),.left,.robber] (by decide) (.inr ⟨3,by decide,by decide⟩)
  · exact T.single (Q:=8) gq qs ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0)] (by decide) (.inr ⟨5,by decide,by decide⟩)
  · exact no q gq qs
  · exact T.single (Q:=10) gq qs ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0)] (by decide) (.inr ⟨5,by decide,by decide⟩)
  · exact q11 q gq qs
  · exact T.single (Q:=12) gq qs ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0)] (by decide) (.inr ⟨5,by decide,by decide⟩)
  · exact q13 q gq qs
  · exact T.single (Q:=14) gq qs ![.robber,.left,(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 0)] (by decide) (.inr ⟨5,by decide,by decide⟩)
  · exact q15 q gq qs
end Op606Dominated

namespace Op606Dominated
open Op606Long

theorem finish {V : Type*} {G : SimpleGraph V} {n t : Nat}
    {f : SimpleGraph.cycleGraph (n+t) ↪g G} {R : Set V} (T : Table (n:=n) (t:=t) f R)
    (shape : ∀ j : Fin n, (9 : Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=3)
    (forced : ∃ z, Gate G R z ∧ signature (n:=n) (t:=t) f z 9) :
    ∃ z, z∉R ∧ (∀ x∈R, G.Adj z x) ∧ ∀ i : Fin (n+t), G.Adj z (f i) ↔ i.val=0 ∨ i.val=3 := by
  obtain ⟨z,g,sig⟩:=forced
  have hn:=T.large
  have small (i : Fin n) (yes : (9:Nat).testBit i.val=true) : i.val≤3 := by rcases (shape i).mp yes with h|h <;> omega
  refine ⟨z,g.1,T.narrow z 9 g sig small,?_⟩
  intro i
  rcases partition (n:=n) (t:=t) (by omega) i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [sig.1,shape]
    dsimp only [site]
    split_ifs <;> omega
  · exact iff_of_false (sig.2 j) (by dsimp [fill]; omega)

theorem zero {V : Type*} {G : SimpleGraph V} {k : Nat} [NeZero k] (hk : 6≤k)
    (hc : G.Connected) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (R : Set V)
    (conn : (G.induce R).Preconnected) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (dom : ∃ a, ∀ x∈R, a=x ∨ G.Adj a x) (r : V) (hr : r∈R)
    (lose : ¬CopsCanWinFrom G (k-3) (Op606Rotation.block f) r) :
    ∃ p, p∉R ∧ (∀ x∈R, G.Adj p x) ∧ ∀ i : Fin k, G.Adj p (f i) ↔ i.val=0 ∨ i.val=3 := by
  by_cases six : k=6
  · subst k
    let T:=extract (n:=6) (t:=0) (by decide) hc hp f R conn far boundary dom r hr lose
    exact finish T (by decide) (force6 T)
  by_cases seven : k=7
  · subst k
    let T:=extract (n:=7) (t:=0) (by decide) hc hp f R conn far boundary dom r hr lose
    exact finish T (by decide) (force7 T)
  obtain ⟨t,rfl⟩ : ∃ t, k=8+t := ⟨k-8,by omega⟩
  let T:=extract (n:=8) (t:=t) (by decide) hc hp f R conn far boundary dom r hr lose
  exact finish T (by decide) (force8 T)

end Op606Dominated

theorem pk_free_hole_dominated_region_loss_requires_pure_three_step_gate {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) {k : Nat} [NeZero k] (hk : 6 ≤ k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (R : Set V)
    (conn : (G.induce R).Preconnected) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (dom : ∃ a, ∀ x∈R, a=x ∨ G.Adj a x) (r : V) (hr : r∈R)
    (lose : ¬CopsCanWinFrom G (k-3) (Op606Rotation.block f) r) (b : Fin k) :
    ∃ p, p∉R ∧ (∀ x∈R, G.Adj p x) ∧ ∀ i : Fin k, G.Adj p (f i) ↔ i=b ∨ i=3+b := by
  let g:=Op606Rotation.turn f b
  have fr x (hx : x∈R) (i : Fin k) : x≠g i ∧ ¬G.Adj x (g i) := far x hx (i+b)
  have bd q (outside : q∉R) (meet : ∃ x∈R, G.Adj x q) : ∃ i, G.Adj q (g i) := by
    obtain ⟨j,hj⟩:=boundary q outside meet
    exact ⟨j-b,by change G.Adj q (f (j-b+b)); simpa only [sub_add_cancel] using hj⟩
  have ex : ∃ y∈R, ¬CopsCanWinFrom G (k-3) (Op606Rotation.block g) y := by
    by_contra! all
    apply lose
    apply Op606Gap.bring hk hp f R far (fun q hq => boundary q hq.1 hq.2) b.val _ r hr
    simpa only [Op606Gap.orientation,Op606FourSites.phase_eq hk b] using all
  obtain ⟨y,hy,lost⟩:=ex
  obtain ⟨p,out,full,sig⟩:=Op606Dominated.zero hk hc hp g R conn fr bd dom y hy lost
  refine ⟨p,out,full,fun i => ?_⟩
  have h:=sig (i-b)
  change G.Adj p (f (i-b+b)) ↔ _ at h
  rw [sub_add_cancel] at h
  apply h.trans
  have three : (3 : Fin k).val=3 := by change 3%k=3; exact Nat.mod_eq_of_lt (by omega)
  have z : (i-b).val=0 ↔ i-b=0 := by simp only [Fin.ext_iff,Fin.val_zero]
  have t : (i-b).val=3 ↔ i-b=3 := by simp only [Fin.ext_iff,three]
  rw [z,t]
  constructor
  · rintro (h|h)
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr ((sub_eq_iff_eq_add).mp h)
  · rintro (h|h)
    · exact Or.inl (sub_eq_zero.mpr h)
    · exact Or.inr ((sub_eq_iff_eq_add).mpr h)
