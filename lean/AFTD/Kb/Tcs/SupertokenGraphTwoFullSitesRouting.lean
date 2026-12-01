import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenGraphSerialShortestWalk
import AFTD.Kb.Tcs.C

/-!
# supertoken_graph_two_full_sites_routing

Topic: graphs   Node: 08e752985fd4

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

Suppose a connected graph has distances at most m, each vertex has a neighbor less than m from any specified target, and the two ends of each edge admit outside neighbors whose far sets cannot both meet another edge. At capacity s at least two, for k+3 at most 3s, every pair of labelled configurations admits a walk of at most km+1 moves.
-/

open SimpleGraph Finset
namespace TwoStackRoute
variable {V : Type*} [DecidableEq V] {k s m : ℕ}
private abbrev load (x : Fin k → V) (v : V) := (univ.filter fun i => x i = v).card
private abbrev C (V : Type*) [DecidableEq V] (k s : ℕ) := { x : Fin k → V // ∀ v, load x v ≤ s }
private abbrev full (x : C V k s) (v : V) := load x.val v = s
private abbrev loose (x : C V k s) := ∀ v, load x.val v < s
private abbrev single (x : C V k s) := ∀ u v, full x u → full x v → u = v
private abbrev multi (x : C V k s) := ∃ u v, u ≠ v ∧ full x u ∧ full x v
private abbrev HG (G : SimpleGraph V) (m : ℕ) := ∀ u v : V, ∃ w, G.Adj u w ∧ G.dist w v < m
private abbrev Out (G : SimpleGraph V) (m : ℕ) := ∀ u v, G.Adj u v → ∃ a b,
  G.Adj u a ∧ a ≠ v ∧ G.Adj v b ∧ b ≠ u ∧
    ∀ p q, G.Adj p q → (G.dist a p < m ∧ G.dist a q < m) ∨ (G.dist b p < m ∧ G.dist b q < m)

private theorem upd (x : Fin k → V) (i : Fin k) (w v : V) :
    load (Function.update x i w) v + (if x i = v then 1 else 0) =
    load x v + (if w = v then 1 else 0) := by
  classical
  simp only [load,card_filter]
  rw [← insert_erase (mem_univ i) (s := (univ : Finset (Fin k)))]
  simp only [sum_insert, notMem_erase, not_false_eq_true, Function.update_self]
  have he : ∀ j ∈ (univ : Finset (Fin k)).erase i,
      (if Function.update x i w j = v then 1 else 0 : ℕ) = (if x j = v then 1 else 0) := by
    intro j hj; rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [sum_congr rfl he]
  omega

private theorem triple (x : Fin k → V) {u v w : V} (h : u ≠ v) (g : u ≠ w) (f : v ≠ w) :
    load x u + load x v + load x w ≤ k := by
  classical
  simp only [load,card_filter, ←sum_add_distrib]
  calc
    _ ≤ ∑ _ : Fin k, 1 := by
      apply sum_le_sum
      intro i hi
      split_ifs <;> simp_all
    _ = _ := by simp

private theorem spare (x : C V k s) (hk : k + 3 ≤ 3*s) {u v : V}
    (hu : full x u) (hv : full x v) (hne : u ≠ v) (w : V) (ha : w ≠ u) (hb : w ≠ v) :
    load x.val w + 3 ≤ s := by
  have := triple x.val hne ha.symm hb.symm
  change load x.val u = s at hu
  change load x.val v = s at hv
  omega

private theorem pick (x : C V k s) {u : V} (hu : full x u) (F : Finset (Fin k))
    (hs : F.card < s) : ∃ i, x.val i = u ∧ i ∉ F := by
  obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card (hs.trans_eq hu.symm)
  exact ⟨i,(mem_filter.mp hi).2,hn⟩

private theorem heavy_pick (x y : C V k s) (hk : k+3 ≤ 3*s) {u p q : V} (hu : full x u)
    (hp : full y p) (hq : s ≤ load y.val q + 1) (hpq : p ≠ q)
    (F : Finset (Fin k)) (hf : F.card ≤ 1) :
    ∃ i, x.val i = u ∧ (y.val i = p ∨ y.val i = q) ∧ i ∉ F := by
  classical
  let A := univ.filter fun i => y.val i = p
  let B := univ.filter fun i => y.val i = q
  have dis : Disjoint A B := disjoint_left.mpr (by
    intro i ia ib; exact hpq ((mem_filter.mp ia).2.symm.trans (mem_filter.mp ib).2))
  let D := univ \ (A ∪ B)
  have hd : D.card + (load y.val p + load y.val q) = k := by
    rw [← card_union_of_disjoint dis]
    simpa [D] using card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  have hsmall : (F ∪ D).card < s := by
    have := card_union_le F D
    change load y.val p = s at hp
    omega
  obtain ⟨i,hi,hn⟩ := pick x hu (F ∪ D) hsmall
  have hid : i ∉ D := fun h => hn (mem_union_right _ h)
  have hh : y.val i = p ∨ y.val i = q := by
    by_cases eq : y.val i = p
    · exact Or.inl eq
    · exact Or.inr (by simpa [D,A,B,eq] using hid)
  exact ⟨i,hi,hh,fun h => hn (mem_union_left _ h)⟩

private structure Prep (G : SimpleGraph V) (x : C V k s) where
  dst : C V k s
  walk : (supertoken_graph G k s).Walk x dst
  labels : Finset (Fin k)
  length : walk.length = labels.card
  same : ∀ i ∉ labels, dst.val i = x.val i
private abbrev ok {G : SimpleGraph V} {x : C V k s} (P : Prep G x) (y : C V k s) (m : ℕ)
    (except : Finset (Fin k)) := ∀ i ∈ P.labels, i ∉ except → G.dist (P.dst.val i) (y.val i) < m

private def idle (G : SimpleGraph V) (x : C V k s) : Prep G x :=
  ⟨x, .nil, ∅, rfl, fun _ _ => rfl⟩

private def move (G : SimpleGraph V) (x : C V k s) (i : Fin k) (w : V) (h : G.Adj (x.val i) w)
    (hw : load x.val w < s) : Prep G x := by
  classical
  let z : C V k s := ⟨Function.update x.val i w,by
    intro v
    have hh := upd x.val i w v
    have hv := x.property v
    split_ifs at hh with a b b <;> subst_vars <;> omega⟩
  have adj : (supertoken_graph G k s).Adj x z := by
    refine ⟨i,?_, fun j hj => ?_⟩
    · simpa [z] using h
    · simp [z,Function.update_of_ne hj]
  exact ⟨z,.cons adj .nil,{i}, by simp, fun j hj => by
    simp only [mem_singleton] at hj
    simp [z,Function.update_of_ne hj]⟩

private theorem finish {G : SimpleGraph V} (hc : G.Connected) (hd : ∀ u v, G.dist u v ≤ m)
    {x y : C V k s} (P : Prep G x) (Q : Prep G y) {A B : Finset (Fin k)}
    (hA : ok P y m A) (hB : ok Q x m B) (hab : (A ∪ B).card ≤ 1)
    (hdis : Disjoint P.labels Q.labels) (hs : single P.dst) (hl : loose Q.dst) :
    ∃ p : (supertoken_graph G k s).Walk x y, p.length ≤ k*m+1 := by
  classical
  obtain ⟨r,hr⟩ := supertoken_graph_serial_shortest_walk G hc P.dst Q.dst (by
    intro u v hu hv
    exact hs u v (le_antisymm (P.dst.property u) hu) (le_antisymm (P.dst.property v) hv)) hl
  refine ⟨P.walk.append (r.append Q.walk.reverse),?_⟩
  rw [Walk.length_append,Walk.length_append,Walk.length_reverse,P.length,Q.length,hr]
  have point (i : Fin k) : (if i ∈ P.labels then 1 else 0) + (if i ∈ Q.labels then 1 else 0) +
      G.dist (P.dst.val i) (Q.dst.val i) ≤ m + (if i ∈ A ∪ B then 1 else 0) := by
    have hd' := hd (P.dst.val i) (Q.dst.val i)
    by_cases hi : i ∈ P.labels
    · have hj := disjoint_left.mp hdis hi
      rw [if_pos hi,if_neg hj,Q.same i hj] at *
      by_cases he : i ∈ A ∪ B
      · rw [if_pos he]; omega
      · rw [if_neg he]
        have := hA i hi fun h => he (mem_union_left _ h)
        omega
    · rw [if_neg hi]
      by_cases hj : i ∈ Q.labels
      · rw [if_pos hj,P.same i hi,SimpleGraph.dist_comm (u := x.val i)] at *
        by_cases he : i ∈ A ∪ B
        · rw [if_pos he]; omega
        · rw [if_neg he]
          have := hB i hj fun h => he (mem_union_right _ h)
          omega
      · rw [if_neg hj]; omega
  have total := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => point i)
  simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  norm_cast at total
  omega

end TwoStackRoute

namespace TwoStackRoute
variable {V : Type*} [DecidableEq V] {k s m : ℕ} {G : SimpleGraph V}
private abbrev ready (G : SimpleGraph V) (x y : C V k s) (m fee count : ℕ)
    (F : Finset (Fin k)) (mode : C V k s → Prop) := ∃ (P : Prep G x) (E : Finset (Fin k)),
    E.card ≤ fee ∧ ok P y m E ∧ Disjoint P.labels F ∧ mode P.dst ∧ P.labels.card ≤ count
private abbrev weak (G : SimpleGraph V) (x y : C V k s) (m fee : ℕ) :=
  ready G x y m fee 1 ∅ single
private abbrev strong (G : SimpleGraph V) (x y : C V k s) (m fee : ℕ) :=
  ∀ F : Finset (Fin k), F.card ≤ 1 → ready G x y m fee 2 F loose
private abbrev work (G : SimpleGraph V) (x y : C V k s) (m : ℕ) :=
  ∃ p : (supertoken_graph G k s).Walk x y, p.length ≤ k*m+1
private theorem rev {x y : C V k s} (h : work G x y m) : work G y x m := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by simpa using hp⟩
private theorem meet (hc : G.Connected) (hd : ∀ u v, G.dist u v ≤ m)
    {x y : C V k s} {a b : ℕ} (h : weak G x y m a) (g : strong G y x m b)
    (hab : a+b ≤ 1) : work G x y m := by
  obtain ⟨P,E,he,hok,_,hs,hlen⟩ := h
  obtain ⟨Q,D,hf,hq,hdis,hl,_⟩ := g P.labels hlen
  exact finish hc hd P Q hok hq (by have := card_union_le E D; omega) hdis.symm hs hl

private theorem noneReady (x y : C V k s) (F : Finset (Fin k)) (mode : C V k s → Prop)
    (hm : mode x) (fee count : ℕ) : ready G x y m fee count F mode := by
  refine ⟨idle G x,∅,by simp,?_,?_,hm,by simp [idle]⟩
  · simp [ok,idle]
  · simp [idle]

private theorem moveFull (x : C V k s) (i : Fin k) (a : V) (h : G.Adj (x.val i) a)
    (free : load x.val a + 2 ≤ s) :
    ∃ P : Prep G x, P.labels = {i} ∧ P.dst.val = Function.update x.val i a ∧
      ∀ w, full P.dst w → w ≠ x.val i ∧ full x w := by
  let P := move G x i a h (by omega)
  refine ⟨P,rfl,rfl,?_⟩
  intro w hw
  change load (Function.update x.val i a) w = s at hw
  have hh := upd x.val i a w
  have hx := x.property w
  have ne := h.ne
  change w ≠ x.val i ∧ load x.val w = s
  by_cases wi : w = x.val i
  · subst w
    rw [if_pos rfl,if_neg ne.symm] at hh
    omega
  · refine ⟨wi,?_⟩
    rw [if_neg (Ne.symm wi)] at hh
    by_cases wa : w = a
    · subst w
      rw [if_pos rfl] at hh
      omega
    · rw [if_neg (Ne.symm wa)] at hh
      omega

private theorem twoPrep (x : C V k s) (hk : k+3 ≤ 3*s) {i j : Fin k} (a b : V)
    (hu : full x (x.val i)) (hv : full x (x.val j)) (hne : x.val i ≠ x.val j)
    (hai : G.Adj (x.val i) a) (haj : a ≠ x.val j)
    (hbj : G.Adj (x.val j) b) (hbi : b ≠ x.val i) :
    ∃ P : Prep G x, P.labels = {i,j} ∧ P.dst.val i = a ∧ P.dst.val j = b ∧ loose P.dst := by
  classical
  have ij : i ≠ j := fun h => hne (congrArg x.val h)
  have sa := spare x hk hu hv hne a hai.ne.symm haj
  have sb := spare x hk hu hv hne b hbi hbj.ne.symm
  obtain ⟨Q,hQ,hupd,fullQ⟩ := moveFull x i a hai (by omega)
  have qj : Q.dst.val j = x.val j := by simp [hupd,Function.update_of_ne ij.symm]
  have newfree : load Q.dst.val b + 2 ≤ s := by
    rw [hupd]; have := upd x.val i a b
    split_ifs at this <;> omega
  obtain ⟨R,hR,hend,fullR⟩ := moveFull Q.dst j b (qj ▸ hbj) newfree
  let T : Prep G x := {
    dst := R.dst
    walk := Q.walk.append R.walk
    labels := {i,j}
    length := by simp [Walk.length_append,Q.length,R.length,hQ,hR,ij]
    same := by
      intro l hl
      have hi : l ≠ i := by rintro rfl; simp at hl
      have hj : l ≠ j := by rintro rfl; simp at hl
      simp [hend,hupd,Function.update_of_ne hi,Function.update_of_ne hj] }
  refine ⟨T,rfl,?_,?_,?_⟩
  · simp [T,hend,hupd,Function.update_of_ne ij]
  · simp [T,hend]
  · intro w
    by_contra! bad
    have ff := fullR w (le_antisymm (T.dst.property w) bad)
    have gg := fullQ w ff.2
    have hh := spare x hk hu hv hne w gg.1 (qj ▸ ff.1)
    have hload : load x.val w = s := gg.2
    omega

private theorem chooseOne (x y : C V k s) {u a : V} {i : Fin k} (hi : x.val i = u)
    (ha : G.Adj u a) (hfree : load x.val a + 2 ≤ s) (F : Finset (Fin k)) (hf : i ∉ F)
    (fee count : ℕ) (hc : 1 ≤ count) (mode : C V k s → Prop)
    (hm : ∀ z : C V k s, (∀ w, full z w → w ≠ u ∧ full x w) → mode z)
    (hg : G.dist a (y.val i) < m ∨ 1 ≤ fee) : ready G x y m fee count F mode := by
  classical
  obtain ⟨P,hP,hupd,hfull⟩ := moveFull x i a (hi ▸ ha) hfree
  have dst : P.dst.val i = a := by simp [hupd]
  have mm := hm P.dst (hi ▸ hfull)
  have dis : Disjoint P.labels F := by simpa [hP] using hf
  rcases hg with g|g
  · exact ⟨P,∅,by simp,by simpa [ok,hP,dst] using g,dis,mm,by simpa [hP] using hc⟩
  · exact ⟨P,{i},by simpa using g,by simp [ok,hP],dis,mm,by simpa [hP] using hc⟩

private theorem chooseTwo (x y : C V k s) (hk : k+3 ≤ 3*s) {u v a b : V} {i j : Fin k}
    (hi : x.val i = u) (hj : x.val j = v) (hu : full x u) (hv : full x v) (hne : u ≠ v)
    (ha : G.Adj u a) (hav : a ≠ v) (hb : G.Adj v b) (hbu : b ≠ u)
    (F : Finset (Fin k)) (fi : i ∉ F) (fj : j ∉ F) (fee : ℕ)
    (ga : G.dist a (y.val i) < m) (gb : G.dist b (y.val j) < m ∨ 1 ≤ fee) :
    ready G x y m fee 2 F loose := by
  classical
  subst u v
  obtain ⟨P,labels,da,db,hl⟩ := twoPrep x hk a b hu hv hne ha hav hb hbu
  have ij : i ≠ j := fun e => hne (congrArg x.val e)
  have dis : Disjoint P.labels F := by simp [labels,fi,fj]
  have n : P.labels.card ≤ 2 := by simp [labels,ij]
  rcases gb with g|g
  · refine ⟨P,∅,by simp,?_,dis,hl,n⟩
    intro l h _
    simp only [labels,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · simpa [da] using ga
    · simpa [db] using g
  · refine ⟨P,{j},by simpa using g,?_,dis,hl,n⟩
    intro l h hh
    have : l = i := by simpa [labels,show l ≠ j by simpa using hh] using h
    simpa [this,da] using ga

end TwoStackRoute

namespace TwoStackRoute
variable {V : Type*} [DecidableEq V] {k s m : ℕ} {G : SimpleGraph V}
private abbrev heavy (G : SimpleGraph V) (y : C V k s) :=
  ∃ p q, G.Adj p q ∧ full y p ∧ s ≤ load y.val q + 1

private theorem noMulti {x : C V k s} (h : ¬ multi x) : single x := by
  intro u v hu hv
  by_contra ne
  exact h ⟨u,v,ne,hu,hv⟩
private theorem leavesSingle (x : C V k s) (hk : k+3 ≤ 3*s) {u v : V}
    (hne : u ≠ v) (hu : full x u) (hv : full x v) (z : C V k s)
    (h : ∀ w, full z w → w ≠ u ∧ full x w) : single z := by
  have uniq (w : V) (hw : full z w) : w = v := by
    by_contra neq
    have hh := spare x hk hu hv hne w (h w hw).1 neq
    have f := (h w hw).2
    change load x.val w = s at f
    omega
  intro a b ha hb
  exact (uniq a ha).trans (uniq b hb).symm
private theorem leavesLoose {x : C V k s} {u : V} (hx : single x) (hu : full x u)
    (z : C V k s) (h : ∀ w, full z w → w ≠ u ∧ full x w) : loose z := by
  intro w
  by_contra! bad
  obtain ⟨ne,hw⟩ := h w (le_antisymm (z.property w) bad)
  exact ne (hx w u hw hu)

private theorem singleStrong (x y : C V k s) (hk : k+3 ≤ 3*s) (hs : 2 ≤ s)
    (hg : HG G m) (ho : Out G m) (hx : single x) (fee : ℕ) (hh : ¬heavy G x ∨ 1 ≤ fee) :
    strong G x y m fee := by
  classical
  intro F hf
  by_cases ex : ∃ u, full x u
  · obtain ⟨u,hu⟩ := ex
    obtain ⟨i,hi,fi⟩ := pick x hu F (by omega)
    obtain ⟨a,ha,good⟩ := hg u (y.val i)
    by_cases fs : load x.val a + 2 ≤ s
    · exact chooseOne x y hi ha fs F fi fee 2 (by decide) loose (leavesLoose hx hu) (.inl good)
    · have he : heavy G x := ⟨u,a,ha,hu,by omega⟩
      obtain ⟨b,c,hb,ba,_,_,_⟩ := ho u a ha
      have sum := triple x.val ha.ne hb.ne ba.symm
      change load x.val u = s at hu
      have sb : load x.val b + 2 ≤ s := by omega
      exact chooseOne x y hi hb sb F fi fee 2 (by decide) loose (leavesLoose hx hu)
        (.inr (hh.resolve_left fun n => n he))
  · apply noneReady
    intro v
    by_contra! he
    exact ex ⟨v,le_antisymm (x.property v) he⟩

private theorem dWeak (x y : C V k s) (hk : k+3 ≤ 3*s) (hs : 2 ≤ s)
    {u v a : V} (hu : full x u) (hv : full x v) (uv : u ≠ v)
    (ha : G.Adj u a) (av : a ≠ v) {i : Fin k} (hi : x.val i = u) (fee : ℕ)
    (good : G.dist a (y.val i) < m ∨ 1 ≤ fee) : weak G x y m fee := by
  apply chooseOne x y hi ha _ ∅ (by simp) fee 1 (by decide) single
    (leavesSingle x hk uv hu hv) good
  have := spare x hk hu hv uv a ha.ne.symm av
  omega

private theorem noEdgeBoth (x y : C V k s) (hk : k+3 ≤ 3*s) (hs : 2 ≤ s) (hg : HG G m)
    {u v : V} (hu : full x u) (hv : full x v) (uv : u ≠ v) (nad : ¬G.Adj u v) :
    strong G x y m 0 ∧ weak G x y m 0 := by
  constructor
  · intro F hf
    obtain ⟨i,hi,fi⟩ := pick x hu F (by omega)
    obtain ⟨j,hj,fj⟩ := pick x hv F (by omega)
    obtain ⟨a,ha,ga⟩ := hg u (y.val i)
    obtain ⟨b,hb,gb⟩ := hg v (y.val j)
    exact chooseTwo x y hk hi hj hu hv uv ha (fun e => nad (e ▸ ha)) hb
      (fun e => nad ((e ▸ hb : G.Adj v u).symm)) F fi fj 0 ga (.inl gb)
  · obtain ⟨i,hi,_⟩ := pick x hu ∅ (by simp; omega)
    obtain ⟨a,ha,ga⟩ := hg u (y.val i)
    exact dWeak x y hk hs hu hv uv ha (fun e => nad (e ▸ ha)) hi 0 (.inl ga)

private theorem anyWeak (x y : C V k s) (hk : k+3 ≤ 3*s) (hs : 2 ≤ s)
    (hg : HG G m) (ho : Out G m) : weak G x y m 1 := by
  classical
  by_cases hx : multi x
  · obtain ⟨u,v,uv,hu,hv⟩ := hx
    obtain ⟨i,hi,_⟩ := pick x hu ∅ (by simp; omega)
    obtain ⟨a,ha,av⟩ : ∃ a, G.Adj u a ∧ a ≠ v := by
      by_cases adj : G.Adj u v
      · obtain ⟨a,b,ha,hav,_⟩ := ho u v adj
        exact ⟨a,ha,hav⟩
      · obtain ⟨a,ha,_⟩ := hg u (y.val i)
        exact ⟨a,ha,fun e => adj (e ▸ ha)⟩
    exact dWeak x y hk hs hu hv uv ha av hi 1 (.inr (by decide))
  · exact noneReady x y ∅ single (noMulti hx) 1 1

private theorem lightStrong (x y : C V k s) (hk : k+3 ≤ 3*s) (hs : 2 ≤ s)
    (hg : HG G m) (ho : Out G m) (hn : ¬ heavy G x) : strong G x y m 0 := by
  classical
  by_cases hx : multi x
  · obtain ⟨u,v,uv,hu,hv⟩ := hx
    apply (noEdgeBoth x y hk hs hg hu hv uv _).1
    intro h
    exact hn ⟨u,v,h,hu,by change load x.val v = s at hv; omega⟩
  · exact singleStrong x y hk hs hg ho (noMulti hx) 0 (.inl hn)

private theorem heavyRoutes (x y : C V k s) (hk : k+3 ≤ 3*s) (hs : 2 ≤ s)
    (hg : HG G m) (ho : Out G m) (hy : heavy G y) :
    strong G x y m 1 ∧ weak G x y m 0 := by
  classical
  by_cases hx : multi x
  · obtain ⟨u,v,uv,hu,hv⟩ := hx
    by_cases edge : G.Adj u v
    · obtain ⟨a,b,ha,av,hb,bu,geom⟩ := ho u v edge
      obtain ⟨p,q,hpq,hp,hq⟩ := hy
      have route {U V' A B : V} (hU : full x U) (hV : full x V') (diff : U ≠ V')
          (hA : G.Adj U A) (dA : A ≠ V') (hB : G.Adj V' B) (dB : B ≠ U)
          (gg : G.dist A p < m ∧ G.dist A q < m) :
          strong G x y m 1 ∧ weak G x y m 0 := by
        have good (F : Finset (Fin k)) (fh : F.card ≤ 1) :
            ∃ i, x.val i = U ∧ i ∉ F ∧ G.dist A (y.val i) < m := by
          obtain ⟨i,hi,hj,fi⟩ := heavy_pick x y hk hU hp hq hpq.ne F fh
          exact ⟨i,hi,fi,hj.elim (fun e => e ▸ gg.1) (fun e => e ▸ gg.2)⟩
        constructor
        · intro F fh
          obtain ⟨i,hi,fi,gi⟩ := good F fh
          obtain ⟨j,hj,fj⟩ := pick x hV F (by omega)
          exact chooseTwo x y hk hi hj hU hV diff hA dA hB dB F fi fj 1 gi (.inr (by decide))
        · obtain ⟨i,hi,_,gi⟩ := good ∅ (by simp)
          exact dWeak x y hk hs hU hV diff hA dA hi 0 (.inl gi)
      rcases geom p q hpq with h|h
      · exact route hu hv uv ha av hb bu h
      · exact route hv hu uv.symm hb bu ha av h
    · obtain ⟨S,W⟩ := noEdgeBoth x y hk hs hg hu hv uv edge
      refine ⟨?_,W⟩
      intro F hf
      obtain ⟨P,E,hE,t⟩ := S F hf
      exact ⟨P,E,by omega,t⟩
  · exact ⟨singleStrong x y hk hs hg ho (noMulti hx) 1 (.inr (by decide)),
      noneReady x y ∅ single (noMulti hx) 0 1⟩

end TwoStackRoute

theorem supertoken_graph_two_full_sites_routing {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hc : G.Connected) {m k s : ℕ} (hs : 2 ≤ s) (hk : k+3 ≤ 3*s)
    (hd : ∀ u v, G.dist u v ≤ m)
    (hg : ∀ u v : V, ∃ w, G.Adj u w ∧ G.dist w v < m)
    (ho : ∀ u v, G.Adj u v → ∃ a b, G.Adj u a ∧ a ≠ v ∧ G.Adj v b ∧ b ≠ u ∧
      ∀ p q, G.Adj p q → (G.dist a p < m ∧ G.dist a q < m) ∨
                            (G.dist b p < m ∧ G.dist b q < m))
    (x y : {f : Fin k → V // ∀ v, (Finset.univ.filter (fun i => f i = v)).card ≤ s}) :
    ∃ p : (supertoken_graph G k s).Walk x y, p.length ≤ k*m+1 := by
  classical
  by_cases hx : TwoStackRoute.heavy G x
  · by_cases hy : TwoStackRoute.heavy G y
    · exact TwoStackRoute.meet hc hd (TwoStackRoute.heavyRoutes x y hk hs hg ho hy).2
        (TwoStackRoute.heavyRoutes y x hk hs hg ho hx).1 (by decide)
    · exact TwoStackRoute.meet hc hd (TwoStackRoute.anyWeak x y hk hs hg ho)
        (TwoStackRoute.lightStrong y x hk hs hg ho hy) (by decide)
  · exact TwoStackRoute.rev (TwoStackRoute.meet hc hd (TwoStackRoute.anyWeak y x hk hs hg ho)
      (TwoStackRoute.lightStrong x y hk hs hg ho hx) (by decide))
