import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleDominatedRegionLossRequiresPureThreeStepGate
import AFTD.Kb.Tcs.SimpleGraphExistsGeodesicVertexFamily
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Support

/-!
# pk_free_hole_dominated_far_region_of_length_eight_to_ten

Topic: graphs   Node: 0c77e3348d5c

Provenance: original. Related work: Structural result for OP-606, arXiv:2610.36290, Conjecture 1.1. Experiments 45998, 46003, 46011, 46032 and 46034. The standard path induced-minor observation appears in https://doi.org/10.1016/j.ipl.2017.06.013.

Let k be eight, nine or ten and let G be a connected graph with no induced path on k vertices and an induced k-cycle. Let R be a preconnected set of vertices outside and nonadjacent to the cycle. Every vertex outside R that has a neighbor in R has a cycle neighbor, and some vertex dominates R in the closed-neighborhood sense. Then k−3 cops initially placed on consecutive cycle sites 3 through k−1 can win from each robber position in R.
-/

namespace Op606Dominated
open Op606Long

def tripMask {n : Nat} [NeZero n] (a : Fin n) := Nat.ofBits (fun i : Fin n => decide (i=a ∨ i=3+a))

def Anchors {V : Type*} {G : SimpleGraph V} {n : Nat} [NeZero n] (f : SimpleGraph.cycleGraph n ↪g G) (R : Set V) :=
  ∀ a : Fin n, ∃ p, Gate G R p ∧ (∀ x∈R, G.Adj p x) ∧ signature (n:=n) (t:=0) f p (tripMask a)

theorem anchors {V : Type*} {G : SimpleGraph V} {n : Nat} [NeZero n] (hn : 6≤n)
    (hc : G.Connected) (hp : IsPkFree G n) (f : SimpleGraph.cycleGraph n ↪g G) (R : Set V)
    (conn : (G.induce R).Preconnected) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (dom : ∃ a, ∀ x∈R, a=x ∨ G.Adj a x) (r : V) (hr : r∈R)
    (lose : ¬CopsCanWinFrom G (n-3) (Op606Rotation.block f) r) : Anchors f R := by
  intro b
  obtain ⟨p,out,full,sig⟩:=pk_free_hole_dominated_region_loss_requires_pure_three_step_gate G hc hn hp f R conn far boundary dom r hr lose b
  refine ⟨p,⟨out,r,hr,(full r hr).symm⟩,full,?_,fun j => Fin.elim0 j⟩
  intro i
  have e : site 0 i=i := Fin.ext (by simp [site])
  simpa only [e,tripMask,Nat.testBit_ofBits_lt _ _ i.isLt,decide_eq_true_eq] using sig i

theorem Table.banAdjacent {V : Type*} {G : SimpleGraph V} {n t : Nat}
    {f : SimpleGraph.cycleGraph (n+t) ↪g G} {R : Set V} (T : Table (n:=n) (t:=t) f R)
    {p q : V} (rp : ∀ x∈R, G.Adj p x) (rq : Gate G R q) {P Q : Nat}
    (ps : signature (n:=n) (t:=t) f p P) (qs : signature (n:=n) (t:=t) f q Q)
    (pq : G.Adj p q) (w : Fin n → Label n)
    (path : ∀ i j, edge P Q true (w i) (w j)=true ↔ Op606StretchedPath.consecutive i.val j.val)
    (ends : t=0 ∨ ∃ c, c+1<n ∧ ∀ i, (pen (w i)=true ↔ i.val=c) ∧ (last (w i)=true ↔ i.val=c+1)) : False := by
  obtain ⟨x,hx,xq⟩:=rq.2
  exact certificate (by have:=T.large; omega) T.free f x p q (T.far x hx) (rp x hx).symm xq ps qs
    (show G.Adj p q ↔ true=true by simp [pq]) w path ends

theorem Table.incompatible_five {V : Type*} {G : SimpleGraph V} {t : Nat}
    {f : SimpleGraph.cycleGraph (9+t) ↪g G} {R : Set V} (T : Table (n:=9) (t:=t) f R)
    {p q : V} (full : ∀ x∈R, G.Adj p x) (gate : Gate G R q)
    (ps : signature (n:=9) (t:=t) f p 9) (qs : signature (n:=9) (t:=t) f q 33) : False := by
  by_cases e : G.Adj p q
  · exact T.banAdjacent full gate ps qs e
      ![.site 1,.site 2,.site 3,.left,.right,.site 5,.site 6,.site 7,.site 8]
      (by decide) (.inr ⟨7,by decide,by decide⟩)
  · exact T.ban full gate ps qs e
      ![.site 2,.site 3,.left,.robber,.right,.site 5,.site 6,.site 7,.site 8]
      (by decide) (.inr ⟨7,by decide,by decide⟩)

theorem eight {V : Type*} {G : SimpleGraph V} {f : SimpleGraph.cycleGraph 8 ↪g G} {R : Set V}
    (T : Table (n:=8) (t:=0) f R) (A : Anchors f R) : False := by
  obtain ⟨p,_,full,ps⟩:=A 0
  obtain ⟨q,gq,_,qs⟩:=A 5
  by_cases e : G.Adj p q
  · exact T.banAdjacent (P:=9) (Q:=33) full gq ps qs e ![(.site 1),(.site 2),(.site 3),.left,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
  · exact T.ban (P:=9) (Q:=33) full gq ps qs e ![(.site 2),(.site 3),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)

theorem nine {V : Type*} {G : SimpleGraph V} {f : SimpleGraph.cycleGraph 9 ↪g G} {R : Set V}
    (T : Table (n:=9) (t:=0) f R) (A : Anchors f R) : False := by
  obtain ⟨p,gp,full,ps⟩:=A 0
  obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,4,5,6] (by decide) p (T.touch p gp) full
  fin_cases m
  · exact nz rfl
  · exact T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inl rfl)
  · exact T.single (Q:=16) gq qs ![(.site 1),(.site 0),(.site 8),(.site 7),(.site 6),(.site 5),(.site 4),.left,.robber] (by decide) (.inl rfl)
  · obtain ⟨y,_,yf,ys⟩:=A 4
    by_cases e : G.Adj y q
    · exact T.banAdjacent (P:=144) (Q:=17) yf gq ys qs e ![(.site 3),(.site 2),(.site 1),(.site 0),.right,.left,(.site 7),(.site 6),(.site 5)] (by decide) (.inl rfl)
    · exact T.ban (P:=144) (Q:=17) yf gq ys qs e ![(.site 2),(.site 1),(.site 0),.right,.robber,.left,(.site 7),(.site 6),(.site 5)] (by decide) (.inl rfl)
  · exact T.single (Q:=32) gq qs ![(.site 2),(.site 1),(.site 0),(.site 8),(.site 7),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)
  · exact T.ban (P:=9) (Q:=33) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
  · exact T.single (Q:=48) gq qs ![(.site 2),(.site 1),(.site 0),(.site 8),(.site 7),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)
  · exact T.ban (P:=9) (Q:=49) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 5),(.site 6),(.site 7)] (by decide) (.inl rfl)
  · exact T.single (Q:=64) gq qs ![(.site 0),(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),.left,.robber] (by decide) (.inl rfl)
  · exact T.ban (P:=9) (Q:=65) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 6),(.site 7),(.site 8)] (by decide) (.inl rfl)
  · exact T.single (Q:=80) gq qs ![(.site 3),(.site 2),(.site 1),(.site 0),(.site 8),(.site 7),(.site 6),.left,.robber] (by decide) (.inl rfl)
  · exact T.ban (P:=9) (Q:=81) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 6),(.site 7),(.site 8)] (by decide) (.inl rfl)
  · exact T.single (Q:=96) gq qs ![(.site 3),(.site 2),(.site 1),(.site 0),(.site 8),(.site 7),(.site 6),.left,.robber] (by decide) (.inl rfl)
  · exact T.ban (P:=9) (Q:=97) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 6),(.site 7),(.site 8)] (by decide) (.inl rfl)
  · exact T.single (Q:=112) gq qs ![(.site 3),(.site 2),(.site 1),(.site 0),(.site 8),(.site 7),(.site 6),.left,.robber] (by decide) (.inl rfl)
  · exact T.ban (P:=9) (Q:=113) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 6),(.site 7),(.site 8)] (by decide) (.inl rfl)

end Op606Dominated

theorem pk_free_hole_dominated_far_region_of_length_eight_or_nine {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) {k : Nat} [NeZero k] (hk : k=8 ∨ k=9)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (R : Set V)
    (conn : (G.induce R).Preconnected) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (dom : ∃ a, ∀ x∈R, a=x ∨ G.Adj a x) (r : V) (hr : r∈R) :
    CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  by_contra lose
  rcases hk with rfl|rfl
  · exact Op606Dominated.eight (Op606Dominated.extract (n:=8) (t:=0) (by decide) hc hp f R conn far boundary dom r hr lose)
      (Op606Dominated.anchors (by decide) hc hp f R conn far boundary dom r hr lose)
  · exact Op606Dominated.nine (Op606Dominated.extract (n:=9) (t:=0) (by decide) hc hp f R conn far boundary dom r hr lose)
      (Op606Dominated.anchors (by decide) hc hp f R conn far boundary dom r hr lose)

namespace Op606Quotient

theorem long_distance {V : Type*} (G : SimpleGraph V) {k : Nat} {x y : V}
    (reach : G.Reachable x y) (len : k≤G.dist x y+1) : SimpleGraph.IsIndContained (SimpleGraph.pathGraph k) G := by
  obtain ⟨v,_,_,distance⟩:=simple_graph_exists_geodesic_vertex_family G rfl reach
  refine ⟨{ toFun:=fun i => v i.val, inj':=?_, map_rel_iff':=?_ }⟩
  · intro i j eq
    change v i.val=v j.val at eq
    have h:=distance i.val j.val (by have:=i.isLt; omega) (by have:=j.isLt; omega)
    rw [eq,SimpleGraph.dist_self] at h
    apply Fin.ext
    rw [Nat.dist] at h
    omega
  · intro i j
    change G.Adj (v i.val) (v j.val) ↔ _
    rw [←SimpleGraph.dist_eq_one_iff_adj,distance _ _ (by have:=i.isLt; omega) (by have:=j.isLt; omega),
      SimpleGraph.pathGraph_adj]
    rcases le_total i.val j.val with h|h
    · rw [Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]; omega

end Op606Quotient

theorem pk_free_graph_has_no_induced_path_branch_model {V : Type*} (G : SimpleGraph V)
    {k : Nat} (hk : 0<k) (hp : IsPkFree G k) (S : Fin k → Set V)
    (nonempty : ∀ i, (S i).Nonempty) (connected : ∀ i, (G.induce (S i)).Preconnected)
    (unique : ∀ x i j, x∈S i → x∈S j → i=j)
    (edges : ∀ i j, i≠j → ((∃ x∈S i, ∃ y∈S j, G.Adj x y) ↔ (SimpleGraph.pathGraph k).Adj i j)) : False := by
  classical
  let T : Set V:={x | ∃ i, x∈S i}
  let H:=G.induce T
  let index (x : T) : Fin k:=x.property.choose
  have mem (x : T) : x.val∈S (index x) := x.property.choose_spec
  let inc (i : Fin k) (x : ↥(S i)) : T:=⟨x.val,i,x.property⟩
  have same (i : Fin k) (x y : ↥(S i)) : H.Reachable (inc i x) (inc i y) := by
    let f : G.induce (S i) →g H:={toFun:=inc i,map_rel':=fun e => e}
    exact (connected i x y).map f
  let pick (i : Fin k) : ↥(S i):=⟨(nonempty i).choose,(nonempty i).choose_spec⟩
  let v (i : Fin k):=inc i (pick i)
  have label (i : Fin k) : index (v i)=i := unique _ _ _ (mem (v i)) (pick i).property
  let zero : Fin k:=⟨0,hk⟩
  let last : Fin k:=⟨k-1,by omega⟩
  have up (n : Nat) (lt : n<k) : H.Reachable (v zero) (v ⟨n,lt⟩) := by
    induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      let i : Fin k:=⟨n,by omega⟩
      let j : Fin k:=⟨n+1,lt⟩
      have ne : i≠j := by intro e; have h:=congrArg Fin.val e; change n=n+1 at h; omega
      have adj : (SimpleGraph.pathGraph k).Adj i j := SimpleGraph.pathGraph_adj.mpr (.inl rfl)
      obtain ⟨x,hx,y,hy,xy⟩:=(edges i j ne).mpr adj
      have bridge : H.Adj (inc i ⟨x,hx⟩) (inc j ⟨y,hy⟩) := xy
      exact (ih (by omega)).trans ((same i (pick i) ⟨x,hx⟩).trans (bridge.reachable.trans (same j ⟨y,hy⟩ (pick j))))
  have lip {x y : T} (e : H.Adj x y) : (index y).val≤(index x).val+1 := by
    by_cases eq : index x=index y
    · rw [eq]; omega
    · have adj:=(edges _ _ eq).mp ⟨x.val,mem x,y.val,mem y,e⟩
      rcases SimpleGraph.pathGraph_adj.mp adj with h|h <;> omega
  have lower {x y : T} (w : H.Walk x y) : (index y).val≤(index x).val+w.length := by
    induction w with
    | nil => simp
    | cons e w ih => have h:=lip e; rw [SimpleGraph.Walk.length_cons]; omega
  have reach : H.Reachable (v zero) (v last) := up _ last.isLt
  obtain ⟨p,d⟩:=reach.exists_walk_length_eq_dist
  have bound:=lower p
  rw [label,label,d] at bound
  have len : k≤H.dist (v zero) (v last)+1 := by
    change k-1≤0+H.dist (v zero) (v last) at bound
    omega
  obtain ⟨f⟩:=Op606Quotient.long_distance H reach len
  exact hp ⟨f.trans (SimpleGraph.Embedding.induce T)⟩

namespace Op606Quotient

def bag {V : Type*} (R : Set V) (a : Option ↥(Rᶜ : Set V)) : Set V :=
  match a with
  | none => R
  | some x => {x.val}

def graph {V : Type*} (G : SimpleGraph V) (R : Set V) : SimpleGraph (Option ↥(Rᶜ : Set V)) where
  Adj a b := a≠b ∧ ∃ x∈bag R a, ∃ y∈bag R b, G.Adj x y
  symm := ⟨by
    rintro a b ⟨n,x,hx,y,hy,e⟩
    exact ⟨Ne.symm n,y,hy,x,hx,e.symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem separate {V : Type*} (R : Set V) (x : V) (i j : Option ↥(Rᶜ : Set V))
    (hi : x∈bag R i) (hj : x∈bag R j) : i=j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (j.property ((show x=j.val from hj) ▸ hi)).elim
  | some i =>
    cases j with
    | none => exact (i.property ((show x=i.val from hi) ▸ hj)).elim
    | some j => exact congrArg some (Subtype.ext ((show x=i.val from hi).symm.trans (show x=j.val from hj)))

theorem free {V : Type*} (G : SimpleGraph V) {k : Nat} (hk : 0<k) (hp : IsPkFree G k)
    (R : Set V) (non : R.Nonempty) (con : (G.induce R).Preconnected) : IsPkFree (graph G R) k := by
  rintro ⟨F⟩
  apply pk_free_graph_has_no_induced_path_branch_model G hk hp (fun i => bag R (F i))
  · intro i
    cases h : F i with
    | none => exact non
    | some x => exact ⟨x.val,rfl⟩
  · intro i
    cases h : F i with
    | none => exact con
    | some x =>
      intro u v
      have same : u=v := Subtype.ext ((show u.val=x.val from u.property).trans (show v.val=x.val from v.property).symm)
      subst v
      exact SimpleGraph.Reachable.refl _
  · intro x i j hi hj
    exact F.injective (separate R x _ _ hi hj)
  · intro i j ne
    rw [←F.map_rel_iff]
    exact ⟨fun h => ⟨fun eq => ne (F.injective eq),h⟩,And.right⟩

theorem exterior {V : Type*} (G : SimpleGraph V) (R : Set V) (x y : ↥(Rᶜ : Set V)) :
    (graph G R).Adj (some x) (some y) ↔ G.Adj x.val y.val := by
  constructor
  · rintro ⟨_,a,ha,b,hb,e⟩
    exact (show a=x.val from ha) ▸ (show b=y.val from hb) ▸ e
  · intro e
    exact ⟨fun eq => e.ne (congrArg Subtype.val (Option.some.inj eq)),x.val,rfl,y.val,rfl,e⟩

theorem center {V : Type*} (G : SimpleGraph V) (R : Set V) (x : ↥(Rᶜ : Set V)) :
    (graph G R).Adj none (some x) ↔ ∃ y∈R, G.Adj y x.val := by
  constructor
  · rintro ⟨_,y,hy,z,hz,e⟩
    exact ⟨y,hy,(show z=x.val from hz) ▸ e⟩
  · rintro ⟨y,hy,e⟩
    exact ⟨by simp,y,hy,x.val,rfl,e⟩

end Op606Quotient

namespace Op606Dominated
open Op606Long

theorem next_four {V : Type*} {G : SimpleGraph V} {t : Nat}
    {f : SimpleGraph.cycleGraph (9+t) ↪g G} {R : Set V} (T : Table (n:=9) (t:=t) f R) (p : V)
    (hit : ∃ i, G.Adj p (f i)) (full : ∀ x∈R, G.Adj p x)
    (ps : signature (n:=9) (t:=t) f p 9) :
    ∃ q, Gate G R q ∧ ¬G.Adj p q ∧ signature (n:=9) (t:=t) f q 17 := by
  obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,4,5,6] (by decide) p hit full
  fin_cases m
  · exact (nz rfl).elim
  · exact (T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),.left] (by decide) (.inr ⟨5,by decide,by decide⟩)).elim
  · exact (T.single (Q:=16) gq qs ![.robber,.left,(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1)] (by decide) (.inr ⟨5,by decide,by decide⟩)).elim
  · exact ⟨q,gq,pq,qs⟩
  · exact (T.single (Q:=32) gq qs ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)).elim
  · exact (T.ban (P:=9) (Q:=33) full gq ps qs pq ![(.site 2),(.site 3),.left,.robber,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)).elim
  · exact (T.single (Q:=48) gq qs ![.robber,.left,(.site 5),(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2)] (by decide) (.inr ⟨4,by decide,by decide⟩)).elim
  · exact (T.ban (P:=9) (Q:=49) full gq ps qs pq ![(.site 2),(.site 3),.left,.robber,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)).elim
  · exact (T.single (Q:=64) gq qs ![.robber,.left,(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3)] (by decide) (.inr ⟨3,by decide,by decide⟩)).elim
  · exact (T.ban (P:=9) (Q:=65) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)).elim
  · exact (T.single (Q:=80) gq qs ![.robber,.left,(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3)] (by decide) (.inr ⟨3,by decide,by decide⟩)).elim
  · exact (T.ban (P:=9) (Q:=81) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)).elim
  · exact (T.single (Q:=96) gq qs ![.robber,.left,(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3)] (by decide) (.inr ⟨3,by decide,by decide⟩)).elim
  · exact (T.ban (P:=9) (Q:=97) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)).elim
  · exact (T.single (Q:=112) gq qs ![.robber,.left,(.site 6),(.site 7),(.site 8),(.site 0),(.site 1),(.site 2),(.site 3)] (by decide) (.inr ⟨3,by decide,by decide⟩)).elim
  · exact (T.ban (P:=9) (Q:=113) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 6),(.site 7),(.site 8)] (by decide) (.inr ⟨7,by decide,by decide⟩)).elim

end Op606Dominated

theorem pk_free_hole_dominated_region_loss_requires_pure_four_step_reply {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) {k : Nat} [NeZero k] (hk : 9≤k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (R : Set V)
    (conn : (G.induce R).Preconnected) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (dom : ∃ a, ∀ x∈R, a=x ∨ G.Adj a x) (r : V) (hr : r∈R)
    (lose : ¬CopsCanWinFrom G (k-3) (Op606Rotation.block f) r)
    (p : V) (full : ∀ x∈R, G.Adj p x) (contact : ∀ i : Fin k, G.Adj p (f i) ↔ i.val=0 ∨ i.val=3) :
    ∃ q, q∉R ∧ (∃ x∈R, G.Adj x q) ∧ ¬G.Adj p q ∧ ∀ i : Fin k, G.Adj q (f i) ↔ i.val=0 ∨ i.val=4 := by
  obtain ⟨t,rfl⟩ : ∃ t, k=9+t := ⟨k-9,by omega⟩
  let T:=Op606Dominated.extract (n:=9) (t:=t) (by decide) hc hp f R conn far boundary dom r hr lose
  have hit : ∃ i, G.Adj p (f i) := ⟨0,(contact 0).mpr (.inl rfl)⟩
  have ps : Op606Long.signature (n:=9) (t:=t) f p 9 := by
    constructor
    · intro i
      have shape : ∀ j : Fin 9, (9:Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=3 := by decide
      rw [contact,shape]
      dsimp only [Op606Long.site]
      split_ifs <;> omega
    · intro j e
      have h:=(contact _).mp e
      dsimp [Op606Long.fill] at h
      omega
  obtain ⟨q,gq,pq,qs⟩:=Op606Dominated.next_four T p hit full ps
  refine ⟨q,gq.1,gq.2,pq,fun i => ?_⟩
  rcases Op606Dominated.partition (n:=9) (t:=t) (by decide) i with ⟨j,rfl⟩|⟨j,rfl⟩
  · have shape : ∀ a : Fin 9, (17:Nat).testBit a.val=true ↔ a.val=0 ∨ a.val=4 := by decide
    rw [qs.1,shape]
    dsimp only [Op606Long.site]
    split_ifs <;> omega
  · exact iff_of_false (qs.2 _) (by dsimp [Op606Long.fill]; omega)

namespace Op606Dominated
open Op606Long

theorem four10_0 {V : Type*} {G : SimpleGraph V} {f : SimpleGraph.cycleGraph 10 ↪g G} {R : Set V}
    (T : Table (n:=10) (t:=0) f R) (A : Anchors f R) :
    ∃ q, Gate G R q ∧ signature (n:=10) (t:=0) f q 17 := by
  obtain ⟨p,gp,full,ps⟩:=A 0
  obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![0,4,5,6] (by decide) p (T.touch p gp) full
  fin_cases m
  · exact (nz rfl).elim
  · exact (T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 9),(.site 0),.left] (by decide) (.inl rfl)).elim
  · exact (T.single (Q:=16) gq qs ![(.site 1),(.site 0),(.site 9),(.site 8),(.site 7),(.site 6),(.site 5),(.site 4),.left,.robber] (by decide) (.inl rfl)).elim
  · exact ⟨q,gq,qs⟩
  · exact (T.single (Q:=32) gq qs ![(.site 2),(.site 1),(.site 0),(.site 9),(.site 8),(.site 7),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)).elim
  · exact (T.ban (P:=9) (Q:=33) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inl rfl)).elim
  · exact (T.single (Q:=48) gq qs ![(.site 2),(.site 1),(.site 0),(.site 9),(.site 8),(.site 7),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)).elim
  · exact (T.ban (P:=9) (Q:=49) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 5),(.site 6),(.site 7),(.site 8)] (by decide) (.inl rfl)).elim
  · exact (T.single (Q:=64) gq qs ![(.site 3),(.site 2),(.site 1),(.site 0),(.site 9),(.site 8),(.site 7),(.site 6),.left,.robber] (by decide) (.inl rfl)).elim
  · exact (T.ban (P:=9) (Q:=65) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 6),(.site 7),(.site 8),(.site 9)] (by decide) (.inl rfl)).elim
  · exact (T.single (Q:=80) gq qs ![(.site 3),(.site 2),(.site 1),(.site 0),(.site 9),(.site 8),(.site 7),(.site 6),.left,.robber] (by decide) (.inl rfl)).elim
  · exact (T.ban (P:=9) (Q:=81) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 6),(.site 7),(.site 8),(.site 9)] (by decide) (.inl rfl)).elim
  · exact (T.single (Q:=96) gq qs ![(.site 3),(.site 2),(.site 1),(.site 0),(.site 9),(.site 8),(.site 7),(.site 6),.left,.robber] (by decide) (.inl rfl)).elim
  · exact (T.ban (P:=9) (Q:=97) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 6),(.site 7),(.site 8),(.site 9)] (by decide) (.inl rfl)).elim
  · exact (T.single (Q:=112) gq qs ![(.site 3),(.site 2),(.site 1),(.site 0),(.site 9),(.site 8),(.site 7),(.site 6),.left,.robber] (by decide) (.inl rfl)).elim
  · exact (T.ban (P:=9) (Q:=113) full gq ps qs pq ![(.site 1),(.site 2),(.site 3),.left,.robber,.right,(.site 6),(.site 7),(.site 8),(.site 9)] (by decide) (.inl rfl)).elim

theorem four10_5 {V : Type*} {G : SimpleGraph V} {f : SimpleGraph.cycleGraph 10 ↪g G} {R : Set V}
    (T : Table (n:=10) (t:=0) f R) (A : Anchors f R) :
    ∃ q, Gate G R q ∧ signature (n:=10) (t:=0) f q 544 := by
  obtain ⟨p,gp,full,ps⟩:=A 5
  obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query ![5,9,0,1] (by decide) p (T.touch p gp) full
  fin_cases m
  · exact (nz rfl).elim
  · exact (T.single (Q:=32) gq qs ![(.site 2),(.site 1),(.site 0),(.site 9),(.site 8),(.site 7),(.site 6),(.site 5),.left,.robber] (by decide) (.inl rfl)).elim
  · exact (T.single (Q:=512) gq qs ![(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 9),.left] (by decide) (.inl rfl)).elim
  · exact ⟨q,gq,qs⟩
  · exact (T.single (Q:=1) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 9),(.site 0),.left] (by decide) (.inl rfl)).elim
  · exact (T.ban (P:=288) (Q:=33) full gq ps qs pq ![(.site 3),(.site 2),(.site 1),(.site 0),.right,.robber,.left,(.site 8),(.site 7),(.site 6)] (by decide) (.inl rfl)).elim
  · exact (T.single (Q:=513) gq qs ![(.site 1),(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 9),.left] (by decide) (.inl rfl)).elim
  · exact (T.ban (P:=288) (Q:=545) full gq ps qs pq ![(.site 3),(.site 2),(.site 1),(.site 0),.right,.robber,.left,(.site 8),(.site 7),(.site 6)] (by decide) (.inl rfl)).elim
  · exact (T.single (Q:=2) gq qs ![(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 9),(.site 0),(.site 1),.left] (by decide) (.inl rfl)).elim
  · exact (T.ban (P:=288) (Q:=34) full gq ps qs pq ![(.site 4),(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 8),(.site 7),(.site 6)] (by decide) (.inl rfl)).elim
  · exact (T.single (Q:=514) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 9),.left,.robber] (by decide) (.inl rfl)).elim
  · exact (T.ban (P:=288) (Q:=546) full gq ps qs pq ![(.site 4),(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 8),(.site 7),(.site 6)] (by decide) (.inl rfl)).elim
  · exact (T.single (Q:=3) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 9),(.site 0),.left] (by decide) (.inl rfl)).elim
  · exact (T.ban (P:=288) (Q:=35) full gq ps qs pq ![(.site 4),(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 8),(.site 7),(.site 6)] (by decide) (.inl rfl)).elim
  · exact (T.single (Q:=515) gq qs ![(.site 2),(.site 3),(.site 4),(.site 5),(.site 6),(.site 7),(.site 8),(.site 9),.left,.robber] (by decide) (.inl rfl)).elim
  · exact (T.ban (P:=288) (Q:=547) full gq ps qs pq ![(.site 4),(.site 3),(.site 2),(.site 1),.right,.robber,.left,(.site 8),(.site 7),(.site 6)] (by decide) (.inl rfl)).elim

theorem ten {V : Type*} {G : SimpleGraph V} {f : SimpleGraph.cycleGraph 10 ↪g G} {R : Set V}
    (T : Table (n:=10) (t:=0) f R) (A : Anchors f R)
    (r : V) (hr : r∈R) (conn : (G.induce R).Preconnected) : False := by
  obtain ⟨p,gp,ps⟩:=four10_0 T A
  obtain ⟨q,gq,qs⟩:=four10_5 T A
  let H:=Op606Quotient.graph G R
  let siteR (i : Fin 10) : ↥(Rᶜ : Set V):=⟨f i,by
    intro inside
    obtain ⟨j,link⟩:=T.touch p gp
    have off:=T.far (f i) inside (i+1)
    apply off
    apply f.map_rel_iff.mpr
    fin_cases i <;> decide⟩
  let g : SimpleGraph.cycleGraph 10 ↪g H:={
    toFun:=fun i => some (siteR i)
    inj':=fun i j eq => f.injective (congrArg Subtype.val (Option.some.inj eq))
    map_rel_iff':=fun {i j} => (Op606Quotient.exterior G R (siteR i) (siteR j)).trans f.map_rel_iff }
  let u : ↥(Rᶜ : Set V):=⟨p,gp.1⟩
  let v : ↥(Rᶜ : Set V):=⟨q,gq.1⟩
  have far (i : Fin 10) : ¬H.Adj none (g i) := by
    intro e
    obtain ⟨x,hx,adj⟩:=(Op606Quotient.center G R (siteR i)).mp e
    exact T.far x hx i adj
  have tr (z : ↥(Rᶜ : Set V)) (m : Nat) (sig : signature (n:=10) (t:=0) f z.val m) :
      signature (n:=10) (t:=0) g (some z) m :=
    ⟨fun i => (Op606Quotient.exterior G R z (siteR (site 0 i))).trans (sig.1 i),fun j => Fin.elim0 j⟩
  have left:=(Op606Quotient.center G R u).mpr gp.2
  have right:=(Op606Quotient.center G R v).mpr gq.2
  have free:=Op606Quotient.free G (by decide : 0<10) T.free R ⟨r,hr⟩ conn
  by_cases e : H.Adj (some u) (some v)
  · exact certificate (n:=10) (t:=0) (by decide) free g none (some u) (some v) far left right
      (tr u 17 ps) (tr v 544 qs) (show H.Adj (some u) (some v) ↔ true=true by simp [e])
      ![.site 1,.site 2,.site 3,.site 4,.left,.right,.site 9,.site 8,.site 7,.site 6] (by decide) (.inl rfl)
  · exact certificate (n:=10) (t:=0) (by decide) free g none (some u) (some v) far left right
      (tr u 17 ps) (tr v 544 qs) (show H.Adj (some u) (some v) ↔ false=true by simp [e])
      ![.site 1,.site 2,.site 3,.site 4,.left,.robber,.right,.site 9,.site 8,.site 7] (by decide) (.inl rfl)

end Op606Dominated

namespace Op606Dominated
universe u
open Op606Long

theorem sparse_contradiction {V : Type u} {G : SimpleGraph V} {n t : Nat}
    {f : SimpleGraph.cycleGraph (n+t) ↪g G} {R : Set V} (T : Table (n:=n) (t:=t) f R)
    (r : V) (hr : r∈R)
    (small : ∀ z, Gate G R z → ∀ S : Finset (Fin (n+t)), S.card=4 →
      (∀ i, G.Adj z (f i) → i∈S) → ∀ x∈R, G.Adj z x)
    (endgame : ∀ {U : Type u} {H : SimpleGraph U}
      {g : SimpleGraph.cycleGraph (n+t) ↪g H} {u : U}, Op606Long.Table (n:=n) (t:=t) g u → False) : False := by
  classical
  let S : Set V:={x | x=r ∨ (∃ i, x=f i) ∨ ∀ y∈R, G.Adj x y}
  let H:=G.induce S
  let ro : S:=⟨r,.inl rfl⟩
  let g : SimpleGraph.cycleGraph (n+t) ↪g H := {
    toFun:=fun i => ⟨f i,.inr (.inl ⟨i,rfl⟩)⟩
    inj':=fun i j e => f.injective (congrArg Subtype.val e)
    map_rel_iff':=f.map_rel_iff }
  have hp : IsPkFree H (n+t) := by
    rintro ⟨u⟩
    exact T.free ⟨u.trans (SimpleGraph.Embedding.induce S)⟩
  obtain ⟨p,hit,full⟩:=T.start
  apply endgame (g:=g) (u:=ro)
  refine ⟨by have:=T.large; omega,hp,T.far r hr,⟨⟨p,.inr (.inr full)⟩,(full r hr).symm⟩,?_⟩
  intro h inj p rp
  change G.Adj r p.val at rp
  have full : ∀ y∈R, G.Adj p.val y := by
    rcases p.property with eq|⟨i,eq⟩|all
    · exact (rp.ne eq.symm).elim
    · exact (T.far r hr i (eq ▸ rp)).elim
    · exact all
  have gate : Gate G R p.val := ⟨fun inside => (G.loopless.irrefl _) (full _ inside),r,hr,rp⟩
  obtain ⟨q,gq,pq,m,nz,qs⟩:=T.query h inj p.val (T.touch p.val gate) full
  let W:=Finset.univ.image (fun j : Fin 4 => site t (h j))
  have one : Function.Injective (fun j : Fin 4 => site t (h j)) := site_inj.comp inj
  have size : W.card=4 := (Finset.card_image_of_injective _ one).trans (by decide)
  have support (i : Fin (n+t)) (e : G.Adj q (f i)) : i∈W := by
    rcases partition (n:=n) (t:=t) (by have:=T.large; omega) i with ⟨a,rfl⟩|⟨a,rfl⟩
    · have yes:=(qs.1 a).mp e
      simp only [mask,Nat.testBit_ofBits_lt _ _ a.isLt,decide_eq_true_eq] at yes
      obtain ⟨j,eq,_⟩:=yes
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg (site t) eq⟩
    · exact (qs.2 a e).elim
  have fullq:=small q gq W size support
  exact ⟨⟨q,.inr (.inr fullq)⟩,(fullq r hr).symm,pq,m,nz,qs⟩

end Op606Dominated

theorem pk_free_hole_dominated_far_region_of_sparse_complete_gates {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) {k : Nat} [NeZero k] (hk : 8≤k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (R : Set V)
    (conn : (G.induce R).Preconnected) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (dom : ∃ a, ∀ x∈R, a=x ∨ G.Adj a x)
    (small : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∀ S : Finset (Fin k), S.card=4 →
      (∀ i, G.Adj q (f i) → i∈S) → ∀ x∈R, G.Adj q x)
    (r : V) (hr : r∈R) : CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  by_contra lose
  by_cases eight : k=8
  · subst k
    let T:=Op606Dominated.extract (n:=8) (t:=0) (by decide) hc hp f R conn far boundary dom r hr lose
    exact Op606Dominated.sparse_contradiction T r hr (fun z gz => small z gz.1 gz.2) (fun T => Op606Long.impossible_8 T)
  · obtain ⟨t,rfl⟩ : ∃ t, k=9+t := ⟨k-9,by omega⟩
    let T:=Op606Dominated.extract (n:=9) (t:=t) (by decide) hc hp f R conn far boundary dom r hr lose
    exact Op606Dominated.sparse_contradiction T r hr (fun z gz => small z gz.1 gz.2) (fun T => Op606Long.impossible_9 T)

theorem pk_free_hole_dominated_far_region_of_length_eight_to_ten {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) {k : Nat} [NeZero k] (lo : 8≤k) (hi : k≤10)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (R : Set V)
    (conn : (G.induce R).Preconnected) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (dom : ∃ a, ∀ x∈R, a=x ∨ G.Adj a x) (r : V) (hr : r∈R) :
    CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  by_cases ten : k=10
  · subst k
    by_contra lose
    exact Op606Dominated.ten (Op606Dominated.extract (n:=10) (t:=0) (by decide) hc hp f R conn far boundary dom r hr lose)
      (Op606Dominated.anchors (by decide) hc hp f R conn far boundary dom r hr lose) r hr conn
  · exact pk_free_hole_dominated_far_region_of_length_eight_or_nine G hc (by omega) hp f R conn far boundary dom r hr
