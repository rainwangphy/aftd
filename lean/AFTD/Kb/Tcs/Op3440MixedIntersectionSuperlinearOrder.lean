import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionNineOrder
import AFTD.Kb.Tcs.Op3440MixedIntersectionOrder
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440OffPathCycleScale
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.M

/-!
# op3440_mixed_intersection_superlinear_order

Topic: graphs   Node: 2f590e92e0e5

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1. Related two-cycle and two-path small-order theorems in arXiv:2611.07145. Here we prove a superlinear order range for the exact mixed intersection bound by recombination through a common landing.

Let k ≥ 2 and q ≥ 0 be integers with 7(q+1)² ≤ k. In any finite simple k-connected graph G with n vertices satisfying n+k < 2(q+2)(k−q)+2, any longest simple path and any longest simple cycle have at least k common vertices. Path and cycle lengths are maximized over all endpoints and all base vertices respectively.
-/

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

def Access (P : G.Walk a b) (x : V) (i : ℕ) : Prop :=
  ∃ (u w : V) (Q : G.Walk u w), Detour Q ∧ (∀ v, v ∈ Q.support ↔ v ∈ P.support) ∧
    pos Q x ≤ i

lemma Access.limit (h : Access P x i) (hx : x ∈ P.support) {p : G.Walk y x} (hp : p.IsPath)
    (ho : ∀ v ∈ p.support, v ∈ P.support → v = x) : p.length ≤ i := by
  obtain ⟨u,w,Q,hq,hv,hi⟩ := h
  obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp ((hv _).mpr hx)
  have h' := hq.2 _ _ _ (join hp hq.1.of_append_right (fun v h1 h2 =>
    ho v h1 ((hv _).mp (support_subset_support_append_right l r h2))))
  rw [length_append,length_append] at h'
  rw [pos_prefix _ _ hq.1.of_append_left] at hi
  omega

lemma Access.closed (h : Access P x 0) (hx : x ∈ P.support) : ClosedAt P x := by
  intro v hv
  by_contra hn
  have := h.limit hx hv.symm.isPath_toWalk (by
    intro u hu hu'
    simp only [Adj.toWalk,support_cons,support_nil,List.mem_cons,List.not_mem_nil,or_false] at hu
    exact hu.resolve_left (fun h => hn (h ▸ hu')))
  simp at this

lemma Access.turn (h : Detour P) (he : G.Adj a y)
    (hx : x ∈ P.support) (hl : pos P x < pos P y) (hi : pos P y ≤ pos P x+i+1) :
    Access P x i := by
  obtain ⟨z,Q,hq,hle,hm,_,hv⟩ := rotate_at h he
  refine ⟨_,_,Q,hq,hm,?_⟩
  let j := pos P y - 1 - pos P x
  have hx' : Q.getVert j = x := by
    rw [hv j (by unfold j; omega),show pos P y-1-j = pos P x by unfold j; omega]
    exact P.getVert_support_idxOf hx
  rw [← hx',pos_get hq.1]
  unfold j
  omega

lemma reflected (h : P.IsPath) (hx : x ∈ P.support) : pos P.reverse x + pos P x = P.length := by
  obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp hx
  rw [reverse_append,pos_prefix _ _ h.of_append_right.reverse,pos_prefix _ _ h.of_append_left,
    length_append,length_reverse,add_comm]

def Away (G : SimpleGraph V) (T : Set V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ p : G.Walk x y, p.IsPath ∧ ∀ v ∈ p.support, v ∈ T

lemma meet_soon (ht : Away G T) (htc : ∀ v ∈ T, v ∉ R.support)
    (ha : ∀ v ∈ T, v ∈ P.support → Access P v 2) (hw : w ∈ T) (hwp : w ∈ P.support)
    (hr : R.IsPath) (hx : x ∈ T) (hy : y ∈ R.support) (he : G.Adj x y)
    (hz : z ∈ R.support) (hl : pos R z = pos R y+2)
    (hn : ∀ v ∈ R.support, pos R y ≤ pos R v → pos R v ≤ pos R z → v ∉ P.support) : False := by
  obtain ⟨p,hp,ht'⟩ := ht x hx w hw
  obtain ⟨v,hv,l,t,rfl,hh⟩ := prefix_hit (p := p) {v | v ∈ P.support} ⟨_,p.end_mem_support,hwp⟩
  have hlt : ∀ u ∈ l.support, u ∈ T := fun _ hu => ht' _ (support_subset_support_append_left _ _ hu)
  obtain ⟨r,h1,h2,h3⟩ := slice hr hy hz (by omega)
  have h4 : (cons he r).IsPath := (cons_isPath_iff ..).mpr
    ⟨h1,fun h => htc _ hx (h3 _ h).1⟩
  have h5 : ((cons he r).reverse.append l).IsPath := by
    apply join h4.reverse hp.of_append_left
    intro u hu hu'
    rw [support_reverse,List.mem_reverse] at hu
    exact (List.mem_cons.mp hu).resolve_right (fun h => htc _ (hlt _ hu') (h3 _ h).1)
  have h6 := (ha _ (hlt _ l.end_mem_support) hv).limit hv h5 (by
    intro u hu hu'
    rw [mem_support_append_iff,support_reverse,List.mem_reverse,support_cons,List.mem_cons] at hu
    rcases hu with (e|h)|h
    · subst u
      exact hh _ l.start_mem_support hu'
    · exact (hn _ (h3 _ h).1 (h3 _ h).2.1 (h3 _ h).2.2 hu').elim
    · exact hh _ h hu')
  rw [length_append,length_reverse,length_cons] at h6
  omega
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

def Out (C : G.Walk c c) (x y : V) : Prop :=
  ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∉ C.support

lemma Out.left (h : Out C x y) : x ∉ C.support := by
  obtain ⟨p,h⟩ := h
  exact h _ p.start_mem_support

lemma Out.symm (h : Out C x y) : Out C y x := by
  obtain ⟨p,h⟩ := h
  exact ⟨p.reverse,fun _ hv => h _ (by simpa only [support_reverse,List.mem_reverse] using hv)⟩

lemma Out.trans (h : Out C x y) (g : Out C y z) : Out C x z := by
  obtain ⟨p,h⟩ := h
  obtain ⟨r,g⟩ := g
  exact ⟨p.append r,fun v hv => ((mem_support_append_iff ..).mp hv).elim (h v) (g v)⟩

lemma Out.self (h : x ∉ C.support) : Out C x x := by
  exact ⟨.nil,by simpa using h⟩

lemma Out.next (h : Out C x y) (e : G.Adj y z) (hz : z ∉ C.support) : Out C x z :=
  h.trans ⟨e.toWalk,by intro v hv; simp at hv; rcases hv with rfl|rfl; exact h.symm.left; exact hz⟩

lemma away_out (C : G.Walk c c) (w : V) : Away G {v | Out C w v} := by
  intro x hx y hy
  obtain ⟨p,hp⟩ := Out.trans (Out.symm hx) hy
  refine ⟨p.bypass,p.bypass_isPath,?_⟩
  intro v hv
  obtain ⟨l,r,he⟩ := mem_support_iff_exists_append.mp (p.support_bypass_subset_support hv)
  subst p
  exact Out.trans hx ⟨l,fun _ h => hp _ (support_subset_support_append_left _ _ h)⟩

def Short (C : G.Walk c c) (q : ℕ) : Prop :=
  ∀ ⦃x y⦄ (l : G.Walk x y), l.IsPath → (∀ v ∈ l.support, v ∉ C.support) → l.length < q

lemma short_cycle (hG : simple_graph_is_k_connected G k) (hk : 2 ≤ k) (hq : q < k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (hl : C.length < (q+2)*(k-q)) : Short C q := by
  intro x y l hp ho
  by_contra! hn
  have ht := hp.take q
  have h1 : (l.take q).length = q := by rw [take_length,min_eq_left hn]
  have h2 : (l.take q).support ⊆ l.support := by
    have h3 := support_subset_support_append_left (l.take q) (l.drop q)
    rwa [append_take_drop_eq] at h3
  have := op3440_external_path_circumference G k hk hG C hC hmax (l.take q) ht
    (fun _ h => ho _ (h2 h)) (by omega)
  rw [h1] at this
  omega

def Window (P : G.Walk a b) (q : ℕ) (y : V) : Set V :=
  {v | v ∈ P.support ∧ pos P v < pos P y ∧ pos P y ≤ pos P v+q}

def Full (P : G.Walk a b) (C : G.Walk c c) (q : ℕ) (y : V) : Prop :=
  y ∈ P.support ∧ y ∈ C.support ∧ q < pos P y ∧ ∀ v ∈ Window P q y, v ∉ C.support

lemma window_path (h : P.IsPath) (hx : x ∈ Window P q y) (hz : z ∈ Window P q y) :
    ∃ l : G.Walk x z, l.IsPath ∧ (∀ v ∈ l.support, v ∈ Window P q y) ∧
    l.length = Rect.dist P x z := by
  obtain ⟨hx,hx',hx''⟩ := hx
  obtain ⟨hz,hz',hz''⟩ := hz
  rcases le_total (pos P x) (pos P z) with hl|hl
  · obtain ⟨l,hp,he,hs⟩ := slice h hx hz hl
    refine ⟨l,hp,?_,by unfold Rect.dist; omega⟩
    intro v hv
    obtain ⟨h1,h2,h3⟩ := hs _ hv
    exact ⟨h1,by omega,by omega⟩
  obtain ⟨l,hp,he,hs⟩ := slice h hz hx hl
  refine ⟨l.reverse,hp.reverse,?_,by rw [length_reverse]; unfold Rect.dist; omega⟩
  intro v hv
  obtain ⟨h1,h2,h3⟩ := hs v (by simpa only [support_reverse,List.mem_reverse] using hv)
  exact ⟨h1,by omega,by omega⟩

lemma Full.related (hy : Full P C q y) (h : P.IsPath) (hx : x ∈ Window P q y)
    (hz : z ∈ Window P q y) : Out C x z := by
  obtain ⟨l,_,ho,_⟩ := window_path h hx hz
  exact ⟨l,fun _ hv => hy.2.2.2 _ (ho _ hv)⟩

lemma wing (h : P.IsPath) (hy : Full P C q y) (hx : x ∈ Window P q y) :
    ∃ z, ∃ l : G.Walk x z, l.IsPath ∧ (∀ v ∈ l.support, v ∈ Window P q y) ∧
      q ≤ 2*l.length + 1 := by
  obtain ⟨hm,hl,hl'⟩ := hx
  have hb := pos_lt _ hy.1
  have hf := hy.2.2.1
  have h1 : ∃ j, j < pos P y ∧ pos P y ≤ j+q ∧
      q ≤ 2*((pos P x-j)+(j-pos P x)) + 1 := by
    by_cases he : q ≤ 2*(pos P x - (pos P y - q))+1
    · exact ⟨pos P y-q,by omega,by omega,by omega⟩
    exact ⟨pos P y-1,by omega,by omega,by omega⟩
  obtain ⟨j,hj,hj',hd⟩ := h1
  have he : pos P (P.getVert j) = j := by rw [pos_get h,min_eq_left (by omega)]
  have ht : P.getVert j ∈ Window P q y := ⟨P.getVert_mem_support _,by omega,by omega⟩
  obtain ⟨l,hp,hs,hl⟩ := window_path h (show x ∈ Window P q y from ⟨hm,hl,hl'⟩) ht
  exact ⟨_,l,hp,hs,by unfold Rect.dist at hl; omega⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

lemma window_unique (hy : Full P C q y) (hz : Full P C q z)
    (hx : x ∈ Window P q y) (hx' : x ∈ Window P q z) : y = z := by
  obtain ⟨_,h1,h2⟩ := hx
  obtain ⟨_,h3,h4⟩ := hx'
  apply idx hy.1 hz.1
  rcases lt_trichotomy (pos P y) (pos P z) with h|h|h
  · exact (hz.2.2.2 y ⟨hy.1,h,by omega⟩ hy.2.1).elim
  · exact h
  exact (hy.2.2.2 z ⟨hz.1,h,by omega⟩ hz.2.1).elim

lemma component_unique (h : P.IsPath) (hc : Short C q)
    (hy : Full P C q y) (hz : Full P C q z)
    (hx : x ∈ Window P q y) (hu : u ∈ Window P q z) (he : Out C x u) : y = z := by
  by_contra hn
  obtain ⟨p,hp⟩ := he
  obtain ⟨v,hv,w,hw,l,hs,hl,hn',ha,hb⟩ := time_to_hit (p := p) hx hu
    (fun _ _ h1 h2 => hn (window_unique hy hz h1 h2))
  obtain ⟨v',r,hr,hr',hr''⟩ := wing h hy hv
  obtain ⟨w',t,ht,ht',ht''⟩ := wing h hz hw
  have h1 := join hr.reverse hl (fun _ h1 h2 => ha _ h2
    (hr' _ (by simpa only [support_reverse,List.mem_reverse] using h1)))
  have h2 : ((r.reverse.append l).append t).IsPath := by
    apply join h1 ht
    intro m hm hm'
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hm
    rcases hm with h|h
    · exact (hn (window_unique hy hz (hr' _ h) (ht' _ hm'))).elim
    exact hb _ h (ht' _ hm')
  have h3 := hc _ h2 (by
    intro m hm
    rw [mem_support_append_iff,mem_support_append_iff,support_reverse,List.mem_reverse] at hm
    rcases hm with (h|h)|h
    · exact hy.2.2.2 _ (hr' _ h)
    · exact hp _ (hs h)
    · exact hz.2.2.2 _ (ht' _ h))
  have h4 : l.length ≠ 0 := fun he => hn' (eq_of_length_eq_zero he)
  rw [length_append,length_append,length_reverse] at h3
  omega

def Lead (P : G.Walk a b) (q : ℕ) (y : V) := P.getVert (pos P y - (q+1))

lemma Full.before (hy : Full P C q y) (h : P.IsPath) :
    pos P (Lead P q y) + q + 1 = pos P y := by
  have := hy.2.2.1
  have := pos_lt _ hy.1
  unfold Lead
  rw [pos_get h]
  omega

lemma short_site (h : P.IsPath) (hc : Short C q) (hj : q ≤ j) (hl : j ≤ P.length) :
    ∃ v ∈ P.support, v ∈ C.support ∧ pos P v ≤ j ∧ j ≤ pos P v+q := by
  have h1 : pos P (P.getVert (j-q)) = j-q := by rw [pos_get h,min_eq_left (by omega)]
  have h2 : pos P (P.getVert j) = j := by rw [pos_get h,min_eq_left hl]
  obtain ⟨l,hp,he,hs⟩ := slice h (P.getVert_mem_support (j-q)) (P.getVert_mem_support j) (by omega)
  by_contra! hn
  have h3 := hc _ hp (by
    intro v hv hh
    obtain ⟨h1,h2,h3⟩ := hs _ hv
    have := hn v h1 hh (by omega)
    omega)
  omega

lemma Full.site (hy : Full P C q y) (h : P.IsPath) (hc : Short C q) :
    Lead P q y ∈ C.support := by
  have h1 := hy.before h
  have h2 := pos_lt _ hy.1
  obtain ⟨u,hu,hu',hl,hl'⟩ := short_site h hc (j := pos P y-1) (by omega) (by omega)
  have he : u = Lead P q y := by
    apply idx hu (show Lead P q y ∈ P.support from P.getVert_mem_support _)
    by_contra hn
    exact hy.2.2.2 u ⟨hu,by omega,by omega⟩ hu'
  rwa [← he]

end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

lemma at_entrance {Z : G.Walk w w} (hz : Z.IsCycle) (h : Detour P)
    (hv : v ∈ Z.support) {l : G.Walk x v} (hl : l.IsPath)
    (ho : ∀ t ∈ l.support, t ∈ Z.support → t = v) :
    l.length + Z.length ≤ P.length + 1 := by
  let D := Z.rotate v hv
  have hd : D.IsCycle := hz.rotate _
  have he : D.length = Z.length := length_rotate ..
  have hp := join hl hd.isPath_dropLast (fun _ h1 h2 => ho _ h1
    ((mem_support_rotate_iff ..).mp ((mem_dl hd _).mp h2)))
  have := h.2 _ _ _ hp
  rw [length_append] at this
  have := length_dropLast_add_one hd.not_nil
  omega

lemma post_gap {Z : G.Walk w w} (hz : Z.IsCycle) (h : Detour P) (hr : R.IsPath)
    (hy : y ∈ R.support) (hy' : y ∈ Z.support) (hj : j ≤ pos R y)
    (hl : P.length+1 < Z.length + q) :
    ∃ v ∈ R.support, v ∈ Z.support ∧ j ≤ pos R v ∧ pos R v < j+q := by
  have hu := pos_lt _ hy
  have he : pos R (R.getVert j) = j := by rw [pos_get hr,min_eq_left (by omega)]
  obtain ⟨l,m,r,hh⟩ := ordered hr (R.getVert_mem_support j) hy (by omega)
  obtain ⟨v,hv,s,t,hm,ho⟩ := prefix_hit (p := m) {v | v ∈ Z.support}
    ⟨_,m.end_mem_support,hy'⟩
  have heq : R = (l.append s).append (t.append r) := by
    rw [append_assoc,← append_assoc l s,← hm,← hh]
  have hpath := hr
  rw [heq] at hpath
  have h0 := at_entrance hz h hv hpath.of_append_left.of_append_right ho
  have h1 := pos_middle hpath
  have hv' : v ∈ R.support := by
    rw [hh,hm]
    exact support_subset_support_append_left _ _
      (support_subset_support_append_right _ _
        (support_subset_support_append_left _ _ s.end_mem_support))
  rw [← heq] at h1
  exact ⟨v,hv',hv,by omega,by omega⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

lemma spare {Z : G.Walk w w} (hz : Z.IsCycle) (h : Detour P) (hr : R.IsPath)
    (hy : y ∈ R.support) (hy' : y ∈ Z.support)
    (hl : P.length+1 < Z.length + q) (hm : ∀ v ∈ R.support, v ∈ Z.support → v ∈ S) :
    R.length+1 ≤ (S.card+1)*q := by
  classical
  let K := S.biUnion (fun v => Ico (pos R v+1-q) (pos R v+1))
  let L := Ico (R.length+1-q) (R.length+1)
  have hk : K.card ≤ S.card*q := by
    have h0 : K.card ≤ ∑ _v ∈ S, q := card_biUnion_le.trans (sum_le_sum (by
      intro v _
      rw [Nat.card_Ico]
      omega))
    simpa using h0
  have hL : L.card ≤ q := by unfold L; rw [Nat.card_Ico]; omega
  have hs : Icc 0 R.length ⊆ K ∪ L := by
    intro i hi
    have hb := (mem_Icc.mp hi).2
    by_cases hh : R.length+1 < i+q
    · exact mem_union_right _ (mem_Ico.mpr (by omega))
    have he : ∃ v ∈ R.support, v ∈ Z.support ∧ i ≤ pos R v := by
      obtain ⟨v,hv,hv',_,hp⟩ := post_gap hz h hr.reverse
        (show y ∈ R.reverse.support by simpa using hy) hy' (Nat.zero_le _) hl
      have hv'' : v ∈ R.support := by simpa using hv
      have := reflected hr hv''
      exact ⟨_,hv'',hv',by omega⟩
    obtain ⟨v,hv,hv',hh⟩ := he
    obtain ⟨z,hz',hz'',h1,h2⟩ := post_gap hz h hr hv hv' hh hl
    exact mem_union_left _ (mem_biUnion.mpr ⟨z,hm _ hz' hz'',mem_Ico.mpr (by omega)⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Icc] at this
  rw [Nat.add_mul,one_mul]
  omega

lemma reconnect (h : Detour P)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hu : u ∈ P.support) (hv : v ∈ P.support)
    (h1 : pos P x < pos P y) (h2 : pos P y < pos P u) (h3 : pos P u < pos P v)
    (ea : G.Adj a v) (eb : G.Adj b y) :
    ∃ L : G.Walk x u, L.IsPath ∧ L.support ⊆ P.support ∧
      L.length + pos P y + pos P v = P.length + pos P x + pos P u + 2 := by
  obtain ⟨l,hl,ll,sl⟩ := slice h.1 P.start_mem_support hx (by rw [pos_first]; omega)
  obtain ⟨m,hm,lm,sm⟩ := slice h.1 hy hu h2.le
  obtain ⟨r,hr,lr,sr⟩ := slice h.1 hv P.end_mem_support
    (by rw [pos_last h.1]; have := pos_lt _ hv; omega)
  have h4 : (cons ea r).IsPath := (cons_isPath_iff ..).mpr ⟨hr,by
    intro hh
    have := (sr _ hh).2.1
    rw [pos_first] at this
    omega⟩
  have h5 : (cons eb m).IsPath := (cons_isPath_iff ..).mpr ⟨hm,by
    intro hh
    have := (sm _ hh).2.2
    rw [pos_last h.1] at this
    have := pos_lt _ hv
    omega⟩
  have h6 := join hl.reverse h4 (by
    intro t ht ht'
    rw [support_reverse,List.mem_reverse] at ht
    rcases List.mem_cons.mp ht' with he|he
    · exact he
    have := (sl _ ht).2.2
    have := (sr _ he).2.1
    omega)
  refine ⟨_,join h6 h5 ?_,?_,?_⟩
  · intro t ht ht'
    rcases List.mem_cons.mp ht' with he|he
    · exact he
    obtain ⟨_,ha,hb⟩ := sm _ he
    rw [mem_support_append_iff,support_reverse,List.mem_reverse,support_cons,List.mem_cons] at ht
    rcases ht with hh|hh|hh
    · have := (sl _ hh).2.2; omega
    · rw [hh,pos_first] at ha; omega
    · have := (sr _ hh).2.1; omega
  · intro t ht
    simp only [mem_support_append_iff,support_reverse,List.mem_reverse,support_cons,List.mem_cons] at ht
    rcases ht with (hh|hh|hh)|(hh|hh)
    · exact (sl _ hh).1
    · exact hh.symm ▸ P.start_mem_support
    · exact (sr _ hh).1
    · exact hh.symm ▸ P.end_mem_support
    · exact (sm _ hh).1
  · rw [pos_first] at ll
    rw [pos_last h.1] at lr
    simp only [length_append,length_reverse,length_cons]
    omega
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

def Hook (P : G.Walk a b) (C : G.Walk c c) (x z : V) : Prop :=
  x ∉ C.support ∧ x ∈ P.support ∧ z ∈ C.support ∧ z ∉ P.support ∧
    ∃ p : G.Walk x z, p.IsPath ∧ (∀ v ∈ p.support, v ∈ P.support → v = x) ∧
      ∀ v ∈ p.support, v ∈ C.support → v = z

lemma Hook.rev (h : Hook P C x z) : Hook P.reverse C x z := by
  simpa only [Hook,support_reverse,List.mem_reverse] using h

lemma hook_out (h : Hook P C x z) {p : G.Walk x z} (hp : p.IsPath)
    (ho : ∀ v ∈ p.support, v ∈ C.support → v = z) (hv : v ∈ p.support) (hn : v ≠ z) :
    Out C x v := by
  obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp hv
  refine ⟨l,fun u hu huc => ?_⟩
  exact hp.ne_of_mem_support_of_append hn.symm hu r.end_mem_support
    (ho _ (support_subset_support_append_left _ _ hu) huc)

lemma paired_hooks (hx : Hook P C x z) (hu : Hook P C u z) (hn : ¬ Out C x u) :
    ∃ D : G.Walk u x, Shortcut P D ∧ z ∈ D.support ∧ 2 ≤ D.length ∧
      ∀ v ∈ D.support, v ∈ C.support → v = z := by
  obtain ⟨p,hp,hp',hp''⟩ := hx.2.2.2.2
  obtain ⟨r,hr,hr',hr''⟩ := hu.2.2.2.2
  refine ⟨r.append p.reverse,⟨?_,?_⟩,support_subset_support_append_left _ _ r.end_mem_support,?_,?_⟩
  · apply join hr hp.reverse
    intro v hv hv'
    rw [support_reverse,List.mem_reverse] at hv'
    by_contra hz
    exact hn ((hook_out hx hp hp'' hv' hz).trans (hook_out hu hr hr'' hv hz).symm)
  · intro v hv hw
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    exact hv.imp (fun h => hr' _ h hw) (fun h => hp' _ h hw)
  · have h1 : r.length ≠ 0 := fun e => hu.1 ((eq_of_length_eq_zero e).symm ▸ hu.2.2.1)
    have h2 : p.length ≠ 0 := fun e => hx.1 ((eq_of_length_eq_zero e).symm ▸ hx.2.2.1)
    rw [length_append,length_reverse]
    omega
  · intro v hv hw
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    exact hv.elim (fun h => hr'' _ h hw) (fun h => hp'' _ h hw)

lemma collide (h : Detour P) (hC : C.IsCycle)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hlen : (S.card+2)*q < C.length)
    (hx : Hook P C x z) (hu : Hook P C u z) (hn : ¬ Out C x u)
    (hy : y ∈ P.support) (hv : v ∈ P.support)
    (h1 : pos P x < pos P y) (h2 : pos P y < pos P u) (h3 : pos P u < pos P v)
    (ea : G.Adj a v) (eb : G.Adj b y)
    (hcost : pos P y + pos P v ≤ pos P x + pos P u + q + 1) : False := by
  obtain ⟨L,hl,hs',he⟩ := reconnect h hx.2.1 hy hu.2.1 hv h1 h2 h3 ea eb
  obtain ⟨D,hd,hz,hd',ht⟩ := paired_hooks hx hu hn
  have hdj : L.support.tail.Disjoint D.support.tail := by
    intro t ht hu'
    have h1 := List.mem_of_mem_tail ht
    have h2 := List.mem_of_mem_tail hu'
    rcases hd.2 t h2 (hs' h1) with e|e
    · exact no_tail hd.1 (e ▸ hu')
    · exact no_tail hl (e ▸ ht)
  have hh := hl.isCycle_append hd.1 hdj (.inr hd')
  have h0 := spare (q := q) (S := insert z S) hh h hC.isPath_dropLast
    ((mem_dl hC _).mpr hx.2.2.1) (support_subset_support_append_right _ _ hz)
    (by rw [length_append]; omega) (by
      intro t h1 h2
      have htc := (mem_dl hC _).mp h1
      rcases (mem_support_append_iff ..).mp h2 with h'|h'
      · exact mem_insert_of_mem ((hs _).mpr ⟨hs' h',htc⟩)
      · exact mem_insert.mpr (.inl (ht _ h' htc)))
  rw [length_dropLast_add_one hC.not_nil] at h0
  exact hlen.not_ge (h0.trans (Nat.mul_le_mul_right _ (by have := card_insert_le z S; omega)))
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

structure Ready (P : G.Walk a b) (C : G.Walk c c) (q : ℕ) (y : V) : Prop where
  full : Full P C q y
  ar : G.Adj a y
  br : G.Adj b y
  al : G.Adj a (Lead P q y)
  bl : G.Adj b (Lead P q y)
  alone : ∀ x ∈ Window P q y, ∀ v ∈ P.support, Out C x v → v ∈ Window P q y

lemma Ready.exposed (hy : Ready P C q y) (h : Detour P) (hx : x ∈ Window P q y) :
    ∃ i, 2*i < q ∧ Access P x i := by
  obtain ⟨hxp,h1,h2⟩ := hx
  have h3 := hy.full.before h.1
  by_cases hi : 2*(pos P y - 1 - pos P x) < q
  · exact ⟨_,hi,Access.turn h hy.ar hxp h1 (by omega)⟩
  have h4 := reflected h.1 hxp
  have h5 := reflected h.1 (show Lead P q y ∈ P.support from P.getVert_mem_support _)
  obtain ⟨u,v,Q,hq,hv,hl⟩ := Access.turn h.rev hy.bl (i := pos P x + q - pos P y)
    (show x ∈ P.reverse.support by simpa only [support_reverse,List.mem_reverse] using hxp)
    (by omega) (by omega)
  exact ⟨pos P x+q-pos P y,by omega,_,_,Q,hq,
    fun v => (hv _).trans (by rw [support_reverse,List.mem_reverse]),hl⟩

lemma Ready.unique_side (hy : Ready P C q y) (hv : Ready P C q v)
    (h : Detour P) (hc : Short C q) (hC : C.IsCycle)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hlen : (S.card+2)*q < C.length)
    (hx : x ∈ Window P q y) (hu : u ∈ Window P q v)
    (ex : Hook P C x z) (eu : Hook P C u z) (hle : pos P y < pos P v) : False := by
  have h1 : ¬ Out C x u := fun he => hle.ne (congrArg _
    (component_unique h.1 hc hy.full hv.full hx hu he))
  obtain ⟨hxp,hlx,hrx⟩ := hx
  obtain ⟨hup,hlu,hru⟩ := hu
  have h2 : pos P y < pos P u := by
    by_contra! hn
    exact hv.full.2.2.2 y ⟨hy.full.1,hle,by omega⟩ hy.full.2.1
  by_cases h3 : pos P y + pos P v ≤ pos P x + pos P u + q + 1
  · exact collide h hC hs hlen ex eu h1 hy.full.1 hv.full.1 hlx h2 hlu hv.ar hy.br h3
  have h4 := hy.full.before h.1
  have h5 := hv.full.before h.1
  have hym : Lead P q y ∈ P.support := P.getVert_mem_support _
  have hvm : Lead P q v ∈ P.support := P.getVert_mem_support _
  have h6 : pos P y ≤ pos P (Lead P q v) := by
    by_contra! hn
    exact hv.full.2.2.2 y ⟨hy.full.1,hle,by omega⟩ hy.full.2.1
  have h7 := reflected h.1 hym
  have h8 := reflected h.1 hvm
  have h9 := reflected h.1 hxp
  have h10 := reflected h.1 hup
  have hs' : ∀ v, v ∈ S ↔ v ∈ P.reverse.support ∧ v ∈ C.support := by simpa using hs
  exact collide h.rev hC hs' hlen eu.rev ex.rev (fun h => h1 h.symm)
    (by simpa using hvm) (by simpa using hym) (by omega) (by omega) (by omega)
    hy.bl hv.al (by omega)

lemma Ready.unique (hy : Ready P C q y) (hv : Ready P C q v)
    (h : Detour P) (hc : Short C q) (hC : C.IsCycle)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hlen : (S.card+2)*q < C.length)
    (hx : x ∈ Window P q y) (hu : u ∈ Window P q v)
    (ex : Hook P C x z) (eu : Hook P C u z) : y = v := by
  rcases lt_trichotomy (pos P y) (pos P v) with h1|h1|h1
  · exact (hy.unique_side hv h hc hC hs hlen hx hu ex eu h1).elim
  · exact idx hy.full.1 hv.full.1 h1
  exact (hv.unique_side hy h hc hC hs hlen hu hx eu ex h1).elim

lemma Ready.hook (hy : Ready P C q y) (h : Detour P) (hq : 1 ≤ q)
    (hG : simple_graph_is_k_connected G k) (hk : 2 ≤ k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k) :
    ∃ z, ∃ x ∈ Window P q y, Hook P C x z := by
  have h0 := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hmax
  have he : ∃ r ∈ C.support, r ∉ S := by
    by_contra! hn
    have hsub : C.dropLast.support.toFinset ⊆ S :=
      fun _ h => hn _ ((mem_dl hC _).mp (List.mem_toFinset.mp h))
    have := card_le_card hsub
    rw [List.toFinset_card_of_nodup hC.isPath_dropLast.support_nodup,length_support,
      length_dropLast_add_one hC.not_nil] at this
    omega
  obtain ⟨r,hr,hr'⟩ := he
  let x := P.getVert (pos P y-1)
  have h1 := hy.full.2.2.1
  have h2 := pos_lt _ hy.full.1
  have h3 : pos P x = pos P y-1 := by unfold x; rw [pos_get h.1,min_eq_left (by omega)]
  have hw : x ∈ Window P q y := ⟨P.getVert_mem_support _,by omega,by omega⟩
  obtain ⟨p,hp⟩ := within_cut hG ht x (fun he => hy.full.2.2.2 _ hw ((hs _).mp he).2) r hr'
  have hpb := p.bypass_isPath
  obtain ⟨v,hv,l,m,hee,hl⟩ := prefix_hit (p := p.bypass) {v | v ∈ C.support} ⟨_,p.bypass.end_mem_support,hr⟩
  rw [hee] at hpb
  have hpl := hpb.of_append_left
  have ha : ∀ z ∈ l.support, z ∉ S := fun _ hz => hp _ (p.support_bypass_subset_support (by rw [hee]; exact support_subset_support_append_left _ _ hz))
  obtain ⟨u,hu,z,hz,t,ht',htp,_,h1,h2⟩ := time_to_hit
    (A := {v | v ∈ P.support}) (B := {v | v ∈ C.support}) (p := l)
    hw.1 hv (fun _ h1 h2 h3 => ha _ h1 ((hs _).mpr ⟨h2,h3⟩))
  have huc : u ∉ C.support := fun h => ha _ (ht' t.start_mem_support) ((hs _).mpr ⟨hu,h⟩)
  have ho : Out C x u := by
    obtain ⟨a,b,rfl⟩ := mem_support_iff_exists_append.mp (ht' t.start_mem_support)
    refine ⟨a,fun w hw hwc => ?_⟩
    have h4 := hl _ (support_subset_support_append_left a b hw) hwc
    exact hpl.ne_of_mem_support_of_append (show v ≠ u from fun e => huc (e ▸ hv)) hw b.end_mem_support h4
  exact ⟨z,u,hy.alone _ hw _ hu ho,huc,hu,hz,
    fun h => ha _ (ht' t.end_mem_support) ((hs _).mpr ⟨h,hz⟩),t,htp,h1,h2⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

lemma full_many (h : P.IsPath) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hq : q ≤ k) (hl : (q+1)*(k-(q-1)) ≤ P.length) (hlo : 1 ≤ q) :
    ∃ F : Finset V, k ≤ F.card + (q+1)^2 ∧ ∀ v, v ∈ F ↔ Full P C q v := by
  classical
  let F := S.filter (Full P C q)
  let K := S.biUnion (fun v => Icc (pos P v + 1) (pos P v + q))
  have hk : K.card ≤ q*S.card := by
    apply card_biUnion_le.trans
    simp [Nat.card_Icc,mul_comm]
  have hsub : Icc 0 P.length ⊆ range (q+1) ∪ K ∪ F.image (pos P) := by
    intro i hi
    have hl := (mem_Icc.mp hi).2
    by_cases h3 : i < q+1
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr h3))
    by_cases h0 : i ∈ K
    · exact mem_union_left _ (mem_union_right _ h0)
    have he : pos P (P.getVert i) = i := by rw [pos_get h,min_eq_left hl]
    have hout : ∀ v ∈ Window P q (P.getVert i), v ∉ C.support := by
      intro v hv hvc
      obtain ⟨hh,h1,h2⟩ := hv
      exact h0 (mem_biUnion.mpr ⟨v,(hs _).mpr ⟨hh,hvc⟩,mem_Icc.mpr (by omega)⟩)
    obtain ⟨v,hp,hc,h1,h2⟩ := short_site h hc (j := i) (by omega) hl
    have hv : P.getVert i = v :=
      idx (P.getVert_mem_support _) hp (by by_contra hn; exact hout _ ⟨hp,by omega,by omega⟩ hc)
    have hvc : P.getVert i ∈ C.support := hv.symm ▸ hc
    have hh : Full P C q (P.getVert i) := ⟨P.getVert_mem_support _,hvc,by omega,hout⟩
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr
      ⟨(hs _).mpr ⟨P.getVert_mem_support _,hvc⟩,hh⟩,he⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Icc,Nat.sub_zero] at h1
  have h2 := card_union_le (range (q+1)) K
  rw [card_range] at h2
  have h3 : (F.image (pos P)).card ≤ F.card := card_image_le
  refine ⟨F,?_,?_⟩
  · have h4 := Nat.mul_le_mul_left q (show S.card+1 ≤ k from ht)
    have h5 : k-(q-1)+q = k+1 := by omega
    have h6 := congrArg ((q+1)*·) h5
    nlinarith
  intro v
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(hs _).mpr ⟨h.1,h.2.1⟩,h⟩⟩

open scoped Classical in
lemma window_size (P : G.Walk a b) (q : ℕ) (v : V) :
    (Window P q v).toFinset.card ≤ q := by
  classical
  let I := Ico (pos P v - q) (pos P v)
  have hsub : (Window P q v).toFinset ⊆ I.image P.getVert := by
    intro x hx
    obtain ⟨hm,h1,h2⟩ := Set.mem_toFinset.mp hx
    exact mem_image.mpr ⟨pos P x,mem_Ico.mpr ⟨by omega,h1⟩,P.getVert_support_idxOf hm⟩
  apply (card_le_card hsub).trans
  apply card_image_le.trans
  unfold I
  rw [Nat.card_Ico]
  omega

end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

lemma dense_end (hG : simple_graph_is_k_connected G k) (h : P.IsPath)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hy : Ready P C q y) (hx : x ∈ Window P q y) (ha : Access P x 0) :
    ∃ B : Finset V, B.card ≤ q ∧ ∀ u ∈ S, u ∉ B → G.Adj x u := by
  classical
  let B := S.filter (fun v => ¬ G.Adj x v)
  let D := univ.filter (G.Adj x)
  have hd : k ≤ D.card := Linear.min_deg hG x
  have hsub : D ⊆ (S \ B) ∪ (Window P q y).toFinset := by
    intro u hu
    have hxu := (mem_filter.mp hu).2
    have hup := ha.closed hx.1 _ hxu
    by_cases h : u ∈ C.support
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(hs _).mpr ⟨hup,h⟩,fun h => (mem_filter.mp h).2 hxu⟩)
    exact mem_union_right _ (Set.mem_toFinset.mpr (hy.alone _ hx _ hup
      ((Out.self (hy.full.2.2.2 x hx)).next hxu h)))
  have h0 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (show B ⊆ S from filter_subset _ _)] at h0
  have := window_size P q y
  have : B.card ≤ S.card := card_le_card (filter_subset _ _)
  exact ⟨B,by omega,fun v hv hn => Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hv,h⟩)⟩

lemma stretch (hr : Long R) (hz : z ∈ R.support) (hw : w ∈ R.support)
    (hl : pos R z < pos R w) {p : G.Walk x y} (hp : p.IsPath)
    (ho : ∀ v ∈ p.support, v ∉ R.support) (hzx : G.Adj z x) (hyw : G.Adj y w) :
    pos R z + p.length + 2 ≤ pos R w := by
  have hn : z ≠ w := fun e => hl.ne (congrArg _ e)
  have h0 := (cons_isPath_iff hzx p).mpr ⟨hp,fun h => ho _ h hz⟩
  have h1 : ((cons hzx p).append hyw.toWalk).IsPath := by
    apply join h0 hyw.isPath_toWalk
    intro v hv hw'
    simp only [Adj.toWalk,support_cons,support_nil,List.mem_cons,List.not_mem_nil,or_false] at hv hw'
    rcases hw' with e|e
    · exact e
    subst v
    exact (ho _ (hv.resolve_left hn.symm) hw).elim
  have h2 : ∀ v ∈ ((cons hzx p).append hyw.toWalk).support, v ∈ R.support → v = z ∨ v = w := by
    intro v hv hv'
    simp only [mem_support_append_iff,Adj.toWalk,support_cons,support_nil,List.mem_cons,
      List.not_mem_nil,or_false] at hv
    rcases hv with (h|h)|(h|h)
    · exact .inl h
    · exact (ho _ h hv').elim
    · exact (ho _ (h.symm ▸ p.end_mem_support) hv').elim
    · exact .inr h
  obtain ⟨l,m,r,he⟩ := ordered hr.1 hz hw hl.le
  have hh := hr.1
  have hm := hr.2
  rw [he] at hh hm h2 ⊢
  have h3 := middle_max hh hm hn _ h1 h2
  have h4 := pos_middle hh
  simp only [length_append,length_cons,Adj.toWalk,length_nil] at h3
  omega

lemma reference (hG : simple_graph_is_k_connected G k) (h : Detour P)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hy : Ready P C q y) (hq : 1 ≤ q) (hr : Long R)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support) :
    ∃ B : Finset V, B.card ≤ 2*q ∧ ∀ u ∈ S, u ∉ B → ∀ v ∈ S, v ∉ B →
      pos R u < pos R v → pos R u + q < pos R v := by
  have h1 := pos_lt _ hy.full.1
  have h2 := hy.full.2.2.1
  let x := P.getVert (pos P y-q)
  let z := P.getVert (pos P y-1)
  have hx : pos P x = pos P y-q := by unfold x; rw [pos_get h.1]; omega
  have hz : pos P z = pos P y-1 := by unfold z; rw [pos_get h.1]; omega
  have hx' : x ∈ Window P q y := ⟨P.getVert_mem_support _,by omega,by omega⟩
  have hz' : z ∈ Window P q y := ⟨P.getVert_mem_support _,by omega,by omega⟩
  have ha := Access.turn h hy.ar hz'.1 (by omega) (i := 0) (by omega)
  have hb : Access P x 0 := by
    have h3 := hy.full.before h.1
    have h4 := reflected h.1 hx'.1
    have h5 := reflected h.1 (show Lead P q y ∈ P.support from P.getVert_mem_support _)
    obtain ⟨u,v,Q,hq',hv,hl⟩ := Access.turn h.rev hy.bl (i := 0)
      (show x ∈ P.reverse.support by simpa using hx'.1) (by omega) (by omega)
    exact ⟨_,_,Q,hq',fun v => (hv _).trans (by rw [support_reverse,List.mem_reverse]),hl⟩
  obtain ⟨A,hA,ha'⟩ := dense_end hG h.1 hs ht hy hz' ha
  obtain ⟨B,hB,hb'⟩ := dense_end hG h.1 hs ht hy hx' hb
  refine ⟨A ∪ B,(card_union_le _ _).trans (by omega),?_⟩
  intro u hu hu' v hv hv' hlt
  obtain ⟨l,hl,ho,hll⟩ := window_path h.1 hx' hz'
  have hq' := stretch hr ((he _).mpr ((hs _).mp hu).2) ((he _).mpr ((hs _).mp hv).2) hlt hl
    (fun _ hm hh => hy.full.2.2.2 _ (ho _ hm) ((he _).mp hh))
    (hb' _ hu (fun h => hu' (mem_union_right _ h))).symm
    (ha' _ hv (fun h => hv' (mem_union_left _ h)))
  unfold Rect.dist at hll
  omega
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

lemma Hook.radius (hz : Hook P C x z) (ha : Access P x i)
    (hr : R.IsPath) (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (hj : j ≤ R.length)
    (hd : (pos R z-j) + (j-pos R z) = i) :
    ∃ u ∈ S, (pos R u ≤ j ∧ pos R z ≤ pos R u) ∨ (j ≤ pos R u ∧ pos R u ≤ pos R z) := by
  have hzr := (he _).mpr hz.2.2.1
  have hpos : pos R (R.getVert j) = j := by rw [pos_get hr,min_eq_left hj]
  have hs' : ∃ (l : G.Walk z (R.getVert j)), l.IsPath ∧ l.length = i ∧
      ∀ v ∈ l.support, v ∈ C.support ∧
        ((pos R v ≤ j ∧ pos R z ≤ pos R v) ∨ (j ≤ pos R v ∧ pos R v ≤ pos R z)) := by
    rcases le_total (pos R z) j with h1|h1
    · obtain ⟨l,hp,hl,ht⟩ := slice hr hzr (R.getVert_mem_support j) (by omega)
      refine ⟨l,hp,by omega,?_⟩
      intro v hv
      obtain ⟨hv',h2,h3⟩ := ht _ hv
      exact ⟨(he _).mp hv',.inl (by omega)⟩
    obtain ⟨l,hp,hl,ht⟩ := slice hr (R.getVert_mem_support j) hzr (by omega)
    refine ⟨l.reverse,hp.reverse,by rw [length_reverse]; omega,?_⟩
    intro v hv
    obtain ⟨hv',h2,h3⟩ := ht v (by simpa only [support_reverse,List.mem_reverse] using hv)
    exact ⟨(he _).mp hv',.inr (by omega)⟩
  obtain ⟨l,hl,hl',ht⟩ := hs'
  obtain ⟨p,hp,hp',hp''⟩ := hz.2.2.2.2
  have h0 := join hp hl (fun _ h1 h2 => hp'' _ h1 (ht _ h2).1)
  by_contra hn
  have h1 := ha.limit hz.2.1 h0.reverse (by
    intro v hv hv'
    rw [support_reverse,List.mem_reverse,mem_support_append_iff] at hv
    rcases hv with h|h
    · exact hp' _ h hv'
    exact (hn ⟨v,(hs _).mpr ⟨hv',(ht _ h).1⟩,(ht _ h).2⟩).elim)
  have h2 : p.length ≠ 0 := fun h => hz.1 ((eq_of_length_eq_zero h).symm ▸ hz.2.2.1)
  rw [length_reverse,length_append] at h1
  omega

lemma scarcity (hG : simple_graph_is_k_connected G k) (h : Detour P)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hy : Ready P C q y) (hq : 1 ≤ q) (hr : Long R)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support) :
    ∃ J : Finset ℕ, J.card ≤ (2*q+2)*(2*q+1) ∧
      ∀ x z, Hook P C x z → ∀ i, 2*i < q → Access P x i → pos R z ∈ J := by
  classical
  obtain ⟨B,hB,hb⟩ := reference hG h hs ht hy hq hr he
  let D := insert 0 (insert R.length (B.image (pos R)))
  let J := D.biUnion (fun v => Icc (v-q) (v+q))
  have hD : D.card ≤ 2*q+2 := (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans hB))))
  have hJ : J.card ≤ D.card*(2*q+1) := by
    have h0 : J.card ≤ ∑ _v ∈ D, (2*q+1) := card_biUnion_le.trans (sum_le_sum (by
      intro v _
      rw [Nat.card_Icc]
      omega))
    simpa using h0
  refine ⟨J,hJ.trans (Nat.mul_le_mul_right _ hD),?_⟩
  intro x z hz i hi ha
  have h1 := pos_lt _ ((he _).mpr hz.2.2.1)
  have h2 : ∀ j ∈ D, j ≤ pos R z + q → pos R z ≤ j + q → pos R z ∈ J :=
    fun j hj h1 h2 => mem_biUnion.mpr ⟨j,hj,mem_Icc.mpr (by omega)⟩
  by_cases hlo : pos R z < i
  · exact h2 0 (by simp [D]) (by omega) (by omega)
  by_cases hhi : R.length < pos R z + i
  · exact h2 R.length (by simp [D]) (by omega) (by omega)
  obtain ⟨u,hu,hu'⟩ := hz.radius ha hr.1 he hs (j := pos R z-i) (by omega) (by omega)
  obtain ⟨v,hv,hv'⟩ := hz.radius ha hr.1 he hs (j := pos R z+i) (by omega) (by omega)
  by_cases hub : u ∈ B
  · exact h2 (pos R u) (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hub))) (by omega) (by omega)
  by_cases hvb : v ∈ B
  · exact h2 (pos R v) (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hvb))) (by omega) (by omega)
  have hn : pos R u ≠ pos R z := fun h0 => hz.2.2.2.1
    (idx ((he _).mpr ((hs _).mp hu).2) ((he _).mpr hz.2.2.1) h0 ▸ ((hs _).mp hu).1)
  have := hb u hu hub v hv hvb (by omega)
  omega
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

def Before (P : G.Walk a b) (S : Finset V) (m : ℕ) : Finset ℕ :=
  S.biUnion fun v => Icc (pos P v + 1) (pos P v + m)

def After (P : G.Walk a b) (S : Finset V) (n : ℕ) : Finset ℕ :=
  S.biUnion fun v => Ico (pos P v - n) (pos P v)

def Overlap (P : G.Walk a b) (S : Finset V) (q m : ℕ) :=
  Before P S m ∩ After P S (q-m)

lemma count_twice (h : P.IsPath) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hq : q ≤ k) (hl : (q+1)*(k-(q-1)) ≤ P.length) (hlo : 1 ≤ q)
    {m : ℕ} (hm : m ≤ q) : (Overlap P S q m).card ≤ (q+1)^2 := by
  let U := Before P S m
  let V' := After P S (q-m)
  let L := range m
  let R := Ico (P.length+1-(q-m)) (P.length+1)
  have hu : U.card ≤ m*S.card := by
    apply card_biUnion_le.trans
    simp [Nat.card_Icc,mul_comm]
  have hv : V'.card ≤ S.card*(q-m) := by
    have h0 : V'.card ≤ ∑ _v ∈ S, (q-m) := card_biUnion_le.trans (sum_le_sum (by
      intro v _
      rw [Nat.card_Ico]
      omega))
    simpa using h0
  have hr : R.card ≤ q-m := by unfold R; rw [Nat.card_Ico]; omega
  have hs' : Icc 0 P.length ⊆ (U ∪ V') ∪ S.image (pos P) ∪ (L ∪ R) := by
    intro i hi
    have hb := (mem_Icc.mp hi).2
    by_cases hh : i < m
    · exact mem_union_right _ (mem_union_left _ (mem_range.mpr hh))
    by_cases h0 : P.length < i + (q-m)
    · exact mem_union_right _ (mem_union_right _ (mem_Ico.mpr (by omega)))
    obtain ⟨v,hv,hv',h1,h2⟩ := short_site h hc (j := i+(q-m)) (by omega) (by omega)
    have hvs := (hs v).mpr ⟨hv,hv'⟩
    apply mem_union_left
    rcases lt_trichotomy (pos P v) i with h'|h'|h'
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
        ⟨v,hvs,mem_Icc.mpr (by omega)⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨v,hvs,h'⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨v,hvs,mem_Ico.mpr (by omega)⟩))
  have h1 := (card_le_card hs').trans (card_union_le _ _)
  rw [Nat.card_Icc] at h1
  have h2 := card_union_le (U ∪ V') (S.image (pos P))
  have h3 := card_union_le L R
  have h4 := card_union_add_card_inter U V'
  have h5 : L.card = m := card_range m
  have h6 : (S.image (pos P)).card ≤ S.card := card_image_le
  have h7 : U.card + V'.card ≤ q*S.card := by
    have ha := congrArg (· * S.card) (Nat.add_sub_of_le hm)
    nlinarith
  have h8 : (q+1)*S.card+(q+1) ≤ (q+1)*k := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left (q+1) ht
  have h9 := congrArg ((q+1)*·) (show k-(q-1)+q=k+1 by omega)
  change (U ∩ V').card ≤ _
  have ha : P.length+1 + (U ∩ V').card ≤ q*S.card+S.card+q := by omega
  nlinarith

def Starts (P : G.Walk a b) (C : G.Walk c c) (m : ℕ) :=
  ∀ i < m, P.getVert i ∉ C.support

lemma next_mark (h : Detour P) (hc : Short C q) {m : ℕ} (hm : m < q) (hlo : 0 < m)
    (ha : Starts P C m)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : G.Adj a (P.getVert i)) (hx : P.getVert i ∉ C.support)
    (hi : q < i) (hi' : i+q ≤ P.length) :
    i ∈ After P S (q-m) := by
  by_contra hn
  have h1 : pos P (P.getVert (m-1)) = m-1 := by rw [pos_get h.1]; omega
  have h2 : pos P (P.getVert i) = i := by rw [pos_get h.1]; omega
  have h3 : pos P (P.getVert (i+(q-m))) = i+(q-m) := by rw [pos_get h.1]; omega
  obtain ⟨l,hl,ll,sl⟩ := slice h.1 P.start_mem_support (P.getVert_mem_support (m-1))
    (by rw [pos_first]; omega)
  obtain ⟨r,hr,lr,sr⟩ := slice h.1 (P.getVert_mem_support i) (P.getVert_mem_support (i+(q-m))) (by omega)
  have h4 := (cons_isPath_iff he r).mpr ⟨hr,by
    intro hv
    have := (sr _ hv).2.1
    rw [pos_first] at this
    omega⟩
  have h5 := join hl.reverse h4 (by
    intro t ht ht'
    rw [support_reverse,List.mem_reverse] at ht
    rcases List.mem_cons.mp ht' with e|e
    · exact e
    have := (sl _ ht).2.2
    have := (sr _ e).2.1
    omega)
  have h6 := hc _ h5 (by
    intro v hv hv'
    rw [mem_support_append_iff,support_reverse,List.mem_reverse,support_cons,List.mem_cons] at hv
    rcases hv with hh|hh|hh
    · obtain ⟨hp,_,hp'⟩ := sl _ hh
      apply ha (pos P v) (by omega)
      exact (show P.getVert (pos P v) = v from P.getVert_support_idxOf hp).symm ▸ hv'
    · exact ha 0 hlo (by simpa [hh] using hv')
    obtain ⟨hp,hp1,hp2⟩ := sr _ hh
    have hne : pos P v ≠ pos P (P.getVert i) := fun e =>
      hx (idx hp (P.getVert_mem_support i) e ▸ hv')
    exact hn (mem_biUnion.mpr ⟨v,(hs _).mpr ⟨hp,hv'⟩,mem_Ico.mpr (by omega)⟩))
  rw [pos_first] at ll
  rw [length_append,length_cons,length_reverse] at h6
  omega
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

def Peak (P : G.Walk a b) (C : G.Walk c c) (m : ℕ) : Prop :=
  Starts P C m ∧ ∀ (z : V) (Q : G.Walk z b), Detour Q →
    (∀ v, v ∈ Q.support ↔ v ∈ P.support) → ¬ Starts Q C (m+1)

lemma peak_turn (h : Detour P) (hy : G.Adj a y) {m : ℕ} (hm : Peak P C m)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (hl : m < pos P y) :
    pos P y ∈ Before P S (m+1) := by
  obtain ⟨z,Q,hq,_,hv,_,hg⟩ := rotate_at h hy
  have hn := hm.2 _ Q hq hv
  unfold Starts at hn
  push Not at hn
  obtain ⟨i,hi,hi'⟩ := hn
  rw [hg i (by omega)] at hi'
  have hh := pos_lt _ (h.closed y hy)
  exact mem_biUnion.mpr ⟨_,(hs _).mpr ⟨P.getVert_mem_support _,hi'⟩,mem_Icc.mpr (by
    rw [pos_get h.1]; omega)⟩

lemma missed_overlap (h : Detour P) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    {m : ℕ} (hp : Peak P C m) (hm : m < q) (hlo : 0 < m)
    (he : G.Adj a x) (hx : x ∉ C.support) (hi : q < pos P x) (hi' : pos P x+q ≤ P.length)
    (h1 : pos P x ∉ Overlap P S q m) (h2 : pos P x ∉ Overlap P S q (m+1)) :
    ∃ y, Full P C q y ∧ x ∈ Window P q y := by
  let i := pos P x
  have hget : P.getVert i = x := P.getVert_support_idxOf (h.closed _ he)
  have h3 := peak_turn h he hp hs (by omega)
  have h4 := next_mark h hc hm hlo hp.1 hs (i := i) (by rwa [hget]) (by rwa [hget]) hi hi'
  have h5 : i ∉ Before P S m := fun h => h1 (mem_inter.mpr ⟨h,h4⟩)
  have h6 : i ∉ After P S (q-(m+1)) := fun h => h2 (mem_inter.mpr ⟨h3,h⟩)
  obtain ⟨y,hy,h7⟩ := mem_biUnion.mp h4
  obtain ⟨hy1,hy2⟩ := mem_Ico.mp h7
  have hh : ¬ (pos P y-(q-(m+1)) ≤ i) :=
    fun h => h6 (mem_biUnion.mpr ⟨y,hy,mem_Ico.mpr ⟨h,hy2⟩⟩)
  have h8 := (hs _).mp hy
  change q < i at hi
  refine ⟨y,⟨h8.1,h8.2,by omega,?_⟩,h.closed _ he,hy2,by change pos P y ≤ i+q; omega⟩
  intro v hv hv'
  obtain ⟨hvm,hv1,hv2⟩ := hv
  have hvs := (hs _).mpr ⟨hvm,hv'⟩
  rcases lt_trichotomy (pos P v) i with h'|h'|h'
  · exact h5 (mem_biUnion.mpr ⟨v,hvs,mem_Icc.mpr (by omega)⟩)
  · exact hx (idx hvm (h.closed _ he) h' ▸ hv')
  exact h6 (mem_biUnion.mpr ⟨v,hvs,mem_Ico.mpr (by omega)⟩)

lemma peak_full (hG : simple_graph_is_k_connected G k) (hk : 7*(q+1)^2 ≤ k)
    (h : Detour P) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hl : (q+1)*(k-(q-1)) ≤ P.length) (hlo : 1 ≤ q)
    {m : ℕ} (hp : Peak P C m) (hm : m < q) (hpos : 0 < m) : False := by
  classical
  have hq : q ≤ k := by nlinarith
  obtain ⟨F,hf,hf'⟩ := full_many h.1 hc hs ht hq hl hlo
  have hfs : F ⊆ S := fun v hv => (hs _).mpr ⟨((hf' _).mp hv).1,((hf' _).mp hv).2.1⟩
  have hs1 : (S \ F).card ≤ (q+1)^2 := by rw [card_sdiff_of_subset hfs]; omega
  let D := univ.filter (G.Adj a)
  have hD : k ≤ D.card := Linear.min_deg hG a
  have ha : a ∉ C.support := by simpa using hp.1 0 hpos
  have hw : ∃ W : Finset V, W.card ≤ q ∧
      ∀ x ∈ D, ∀ y, Full P C q y → x ∈ Window P q y → x ∈ W := by
    by_cases ht' : ∃ x ∈ D, ∃ y, Full P C q y ∧ x ∈ Window P q y
    · obtain ⟨x,hx,y,hy,hw⟩ := ht'
      refine ⟨(Window P q y).toFinset,window_size _ _ _,?_⟩
      intro u hu v hv hw'
      have h1 := ((Out.self (hy.2.2.2 _ hw)).next ((mem_filter.mp hx).2.symm) ha).next
        (mem_filter.mp hu).2 (hv.2.2.2 _ hw')
      have he := component_unique h.1 hc hy hv hw hw' h1
      subst v
      exact Set.mem_toFinset.mpr hw'
    exact ⟨∅,by simp,fun x hx y hy hw => (ht' ⟨x,hx,y,hy,hw⟩).elim⟩
  obtain ⟨W,hw,hw'⟩ := hw
  let B := range (q+1) ∪ Ico (P.length+1-q) (P.length+1)
  let O := Overlap P S q m ∪ Overlap P S q (m+1)
  let Z := (S \ F) ∪ W ∪ (B ∪ O).image P.getVert
  have hsub : D ⊆ Z := by
    intro x hx
    have hadj := (mem_filter.mp hx).2
    have hv := h.closed _ hadj
    by_cases hxc : x ∈ C.support
    · have hxf : x ∉ F := by
        intro hxf
        have h1 := (hf' _).mp hxf
        have := h1.2.2.1
        obtain ⟨v,hv',hh⟩ := mem_biUnion.mp (peak_turn h hadj hp hs (by omega))
        obtain ⟨hh,hh'⟩ := mem_Icc.mp hh
        exact h1.2.2.2 v ⟨((hs _).mp hv').1,by omega,by omega⟩ ((hs _).mp hv').2
      exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨(hs _).mpr ⟨hv,hxc⟩,hxf⟩))
    by_cases ho : pos P x ∈ B ∪ O
    · exact mem_union_right _ (mem_image.mpr ⟨_,ho,P.getVert_support_idxOf hv⟩)
    have h1 := pos_lt _ hv
    simp only [B,O,mem_union,mem_range,mem_Ico,not_or] at ho
    obtain ⟨y,hy,hy'⟩ := missed_overlap h hc hs hp hm hpos hadj hxc (by omega) (by omega)
      ho.2.1 ho.2.2
    exact mem_union_left _ (mem_union_right _ (hw' _ hx y hy hy'))
  have h1 : B.card ≤ 2*q+1 := by
    apply (card_union_le _ _).trans
    rw [card_range,Nat.card_Ico]
    omega
  have h2 : O.card ≤ (q+1)^2 + (q+1)^2 := (card_union_le _ _).trans
    (Nat.add_le_add (count_twice h.1 hc hs ht hq hl hlo hm.le) (count_twice h.1 hc hs ht hq hl hlo hm))
  have h3 : D.card ≤ ((q+1)^2+q)+((2*q+1)+((q+1)^2+(q+1)^2)) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hs1 hw))
      (card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2)))))
  nlinarith
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

def High (C : G.Walk c c) (x : V) (q : ℕ) : Prop :=
  ∃ (y : V) (r : G.Walk x y), r.IsPath ∧ r.length+1 = q ∧ ∀ v ∈ r.support, v ∉ C.support

lemma High.few (ha : High C a q) (hG : simple_graph_is_k_connected G k)
    (h : Detour P) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k) :
    ∃ B : Finset V, B.card ≤ q ∧ ∀ u ∈ S, u ∉ B → G.Adj a u := by
  classical
  obtain ⟨y,r,hr,hl,ho⟩ := ha
  let B := S.filter (fun v => ¬ G.Adj a v)
  let D := univ.filter (G.Adj a)
  have hd : k ≤ D.card := Linear.min_deg hG a
  have hsub : D ⊆ (S \ B) ∪ r.support.toFinset := by
    intro u hu
    have hau := (mem_filter.mp hu).2
    have hup := h.closed _ hau
    by_cases h : u ∈ C.support
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(hs _).mpr ⟨hup,h⟩,fun h => (mem_filter.mp h).2 hau⟩)
    apply mem_union_right
    rw [List.mem_toFinset]
    by_contra hn
    have := hc _ ((cons_isPath_iff hau.symm r).mpr ⟨hr,hn⟩) (by
      intro v hv
      exact (List.mem_cons.mp hv).elim (fun he => he.symm ▸ h) (ho v))
    rw [length_cons] at this
    omega
  have h0 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (show B ⊆ S from filter_subset _ _),List.toFinset_card_of_nodup hr.support_nodup,
    length_support] at h0
  have : B.card ≤ S.card := card_le_card (filter_subset _ _)
  exact ⟨B,by omega,fun v hv hn => Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hv,h⟩)⟩

lemma raise_end (hG : simple_graph_is_k_connected G k) (hk : 7*(q+1)^2 ≤ k)
    (h : Detour P) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hl : (q+1)*(k-(q-1)) ≤ P.length) (hlo : 1 ≤ q) :
    ∃ (x : V) (Q : G.Walk x b), Detour Q ∧ High C x q ∧
      ∀ v, v ∈ Q.support ↔ v ∈ P.support := by
  classical
  let L := (range (q+1)).filter (fun i => ∃ (x : V) (Q : G.Walk x b), Detour Q ∧
    (∀ v, v ∈ Q.support ↔ v ∈ P.support) ∧ Starts Q C i)
  obtain ⟨u,R,hr,_,hu,hm⟩ := detour_out hG h hs ht
  have h1 : 1 ∈ L := mem_filter.mpr ⟨mem_range.mpr (by omega),u,R,hr,hm,by
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa using hu⟩
  let m := L.max' ⟨_,h1⟩
  have hmem : m ∈ L := max'_mem _ _
  have hpos : 1 ≤ m := le_max' _ _ h1
  obtain ⟨hm',x,Q,hq,hv,ha⟩ := mem_filter.mp hmem
  have hle := mem_range.mp hm'
  have hlen := le_antisymm (hq.2 _ _ _ h.1) (h.2 _ _ _ hq.1)
  have he : m = q := by
    by_contra hn
    have hp : Peak Q C m := by
      refine ⟨ha,?_⟩
      intro z W hw hw' he'
      have hw'' : m+1 ∈ L := mem_filter.mpr ⟨mem_range.mpr (by omega),
        z,W,hw,fun v => (hw' v).trans (hv v),he'⟩
      exact (Nat.lt_succ_self m).not_ge (show m+1 ≤ m from le_max' _ _ hw'')
    have hs' : ∀ v, v ∈ S ↔ v ∈ Q.support ∧ v ∈ C.support := by
      simp only [hv,hs,implies_true]
    exact peak_full hG hk hq hc hs' ht (by omega) hlo hp (by omega) hpos
  rw [he] at ha
  have hlong : q ≤ Q.length := by
    have hqk : q+1 ≤ k := by nlinarith
    have h2 : 1 ≤ k-(q-1) := by omega
    have := Nat.mul_le_mul_left (q+1) h2
    omega
  have hend : pos Q (Q.getVert (q-1)) = q-1 := by rw [pos_get hq.1]; omega
  obtain ⟨r,hr,hr',ho⟩ := slice hq.1 Q.start_mem_support (Q.getVert_mem_support (q-1))
    (by rw [pos_first]; omega)
  rw [pos_first] at hr'
  refine ⟨_,Q,hq,⟨_,r,hr,by omega,?_⟩,hv⟩
  intro v hv
  obtain ⟨hm,_,hm'⟩ := ho v hv
  have he : Q.getVert (pos Q v) = v := Q.getVert_support_idxOf hm
  exact he ▸ ha (pos Q v) (by omega)
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

lemma remnants (h : P.IsPath) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    {F : Finset V} (hl : k ≤ F.card + (q+1)^2)
    (hf : ∀ v, v ∈ F ↔ Full P C q v) :
    ∃ E : Finset V, E.card ≤ (q+1)^2+1 ∧
      ∀ v ∈ P.support, v ∉ C.support →
        (∃ u ∈ E, Out C v u) ∨ ∃ y ∈ F, v ∈ Window P q y := by
  classical
  have hf' : F ⊆ S := fun v hv => (hs _).mpr ⟨((hf _).mp hv).1,((hf _).mp hv).2.1⟩
  let f := fun u => P.getVert (pos P u-1)
  let E := insert b ((S \ F).image f)
  have he : E.card ≤ (q+1)^2+1 := by
    have h0 := (card_insert_le b ((S \ F).image f)).trans (Nat.succ_le_succ card_image_le)
    rw [card_sdiff_of_subset hf'] at h0
    unfold E
    omega
  refine ⟨E,he,?_⟩
  intro v hv hn
  let D := S.filter (fun y => pos P v < pos P y)
  by_cases hh : D.Nonempty
  · obtain ⟨y,hy,hmin⟩ := exists_min_image D (pos P) hh
    obtain ⟨hys,hlt⟩ := mem_filter.mp hy
    have hyp := ((hs _).mp hys).1
    have hyb := pos_lt _ hyp
    have hpos : pos P (f y) = pos P y-1 := by unfold f; rw [pos_get h]; omega
    have hmem : f y ∈ P.support := P.getVert_mem_support _
    obtain ⟨l,hp,h1,h2⟩ := slice h hv hmem (by omega)
    have ho : ∀ u ∈ l.support, u ∉ C.support := by
      intro u hu hu'
      obtain ⟨hp,h1,h2⟩ := h2 _ hu
      have hne : pos P v ≠ pos P u := fun e => hn ((idx hv hp e).symm ▸ hu')
      have := hmin u (mem_filter.mpr ⟨(hs _).mpr ⟨hp,hu'⟩,by omega⟩)
      omega
    have := hc _ hp ho
    by_cases hF : y ∈ F
    · exact .inr ⟨_,hF,hv,hlt,by omega⟩
    exact .inl ⟨_,mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨hys,hF⟩)),l,ho⟩
  obtain ⟨l,hp,h1,h2⟩ := slice h hv P.end_mem_support
    (by rw [pos_last h]; have := pos_lt _ hv; omega)
  refine .inl ⟨b,mem_insert_self ..,l,?_⟩
  intro u hu hu'
  obtain ⟨hp,h1,h2⟩ := h2 _ hu
  have hne : pos P v ≠ pos P u := fun e => hn ((idx hv hp e).symm ▸ hu')
  exact hh ⟨u,mem_filter.mpr ⟨(hs _).mpr ⟨hp,hu'⟩,by omega⟩⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

lemma plenty (hG : simple_graph_is_k_connected G k)
    (h : Detour P) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hq : q ≤ k) (hl : (q+1)*(k-(q-1)) ≤ P.length) (hlo : 1 ≤ q) (hk : 7*(q+1)^2 ≤ k)
    (ha : High C a q) (hb : High C b q) :
    ∃ W : Finset V, (2*q+2)*(2*q+1) < W.card ∧ ∀ y ∈ W, Ready P C q y := by
  classical
  obtain ⟨F,hf,hf'⟩ := full_many h.1 hc hs ht hq hl hlo
  obtain ⟨E,he,hr⟩ := remnants h.1 hc hs ht hf hf'
  let U := F.filter (fun y => ∃ x ∈ Window P q y, ∃ v ∈ E, Out C x v)
  have hu : U.card ≤ (q+1)^2+1 := by
    have hex : ∀ y : U, ∃ v ∈ E, ∃ x ∈ Window P q y.val, Out C x v := by
      intro y
      obtain ⟨x,hx,v,hv,h⟩ := (mem_filter.mp y.2).2
      exact ⟨v,hv,x,hx,h⟩
    choose f hf1 hf2 using hex
    let g : U → E := fun y => ⟨f y,hf1 y⟩
    have hi : Function.Injective g := by
      intro y z h1
      obtain ⟨x,hx,h2⟩ := hf2 y
      obtain ⟨w,hw,h3⟩ := hf2 z
      have h4 : f y = f z := congrArg Subtype.val h1
      rw [h4] at h2
      exact Subtype.ext (component_unique h.1 hc ((hf' _).mp (mem_filter.mp y.2).1)
        ((hf' _).mp (mem_filter.mp z.2).1) hx hw (h2.trans h3.symm))
    have := Fintype.card_le_of_injective _ hi
    simpa using this.trans (show Fintype.card E ≤ (q+1)^2+1 by simpa using he)
  obtain ⟨A,hA,ha'⟩ := ha.few hG h hc hs ht
  have hs' : ∀ v, v ∈ S ↔ v ∈ P.reverse.support ∧ v ∈ C.support := by simpa using hs
  obtain ⟨B,hB,hb'⟩ := hb.few hG h.rev hc hs' ht
  let f := fun x => P.getVert (pos P x + q + 1)
  let T := A ∪ B
  let M := U ∪ T ∪ T.image f
  have hT := (card_union_le A B).trans (Nat.add_le_add hA hB)
  have hM : M.card ≤ (q+1)^2+1 + 2*(q+q) := by
    have h1 := card_union_le U T
    have h2 := card_union_le (U ∪ T) (T.image f)
    have h3 : (T.image f).card ≤ T.card := card_image_le
    change (U ∪ T ∪ T.image f).card ≤ _
    change T.card ≤ _ at hT
    omega
  refine ⟨F \ M,?_,?_⟩
  · have h1 : F.card ≤ (F \ M).card + M.card := card_le_card_sdiff_add_card
    nlinarith
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  have hh := (hf' y).mp hy
  have hyS := (hs y).mpr ⟨hh.1,hh.2.1⟩
  have hbs := (hs (Lead P q y)).mpr ⟨P.getVert_mem_support _,hh.site h.1 hc⟩
  have hn1 : y ∉ T := fun h => hn (mem_union_left _ (mem_union_right _ h))
  have hn2 : Lead P q y ∉ T := by
    intro hh'
    exact hn (mem_union_right _ (mem_image.mpr ⟨Lead P q y,hh',
      by unfold f; rw [hh.before h.1]; exact P.getVert_support_idxOf hh.1⟩))
  refine ⟨hh,?_,?_,?_,?_,?_⟩
  · exact ha' _ hyS (fun he => hn1 (mem_union_left _ he))
  · exact hb' _ hyS (fun he => hn1 (mem_union_right _ he))
  · exact ha' _ hbs (fun he => hn2 (mem_union_left _ he))
  · exact hb' _ hbs (fun he => hn2 (mem_union_right _ he))
  intro x hx v hv ho
  rcases hr _ hv ho.symm.left with ⟨u,h1,hvu⟩|⟨z,hz,hz'⟩
  · exact (hn (mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨hy,x,hx,u,h1,ho.trans hvu⟩)))).elim
  have h1 := component_unique h.1 hc hh ((hf' _).mp hz) hx hz' ho
  rwa [h1]
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

lemma bound_broken (hG : simple_graph_is_k_connected G k) (hk : 7*(q+1)^2 ≤ k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hl : (q+1)*(k-(q-1)) ≤ C.length) (hlo : 1 ≤ q)
    (ha : High C a q) (hb : High C b q) : False := by
  have hk' : q+2 ≤ k := by nlinarith
  have hd := detour_strict (by omega) hG hC hmax h hs ht
  have hlen : (S.card+2)*q < C.length := by
    have h1 := Nat.mul_le_mul_right q (show S.card+2 ≤ k+1 by omega)
    have h2 : k-(q-1)+q = k+1 := by omega
    have h3 := congrArg ((q+1)*·) h2
    nlinarith
  obtain ⟨W,hw,hw'⟩ := plenty hG h hc hs ht (by omega) (hl.trans hd) hlo hk ha hb
  have h0 : 0 < W.card := by omega
  obtain ⟨y,hy⟩ := card_pos.mp h0
  have he := length_dropLast_add_one hC.not_nil
  have hm := edge_max (adj_penultimate hC.not_nil) he (by
    have := op3440_k_connected_longest_cycle_length_gt G k (by omega) hG C hC hmax
    omega) hmax
  obtain ⟨J,hj,hj'⟩ := scarcity hG h hs ht (hw' _ hy) hlo
    (R := C.dropLast) ⟨hC.isPath_dropLast,hm⟩ (mem_dl hC)
  have hx : ∀ y : W, ∃ z, ∃ x ∈ Window P q y.val, Hook P C x z :=
    fun y => (hw' _ y.2).hook h hlo hG (by omega) hC hmax hs ht
  choose f hf using hx
  have hf' : ∀ y : W, pos C.dropLast (f y) ∈ J := by
    intro y
    obtain ⟨x,hx,hh⟩ := hf y
    obtain ⟨i,hi,ha⟩ := (hw' _ y.2).exposed h hx
    exact hj' _ _ hh i hi ha
  let g : W → J := fun y => ⟨_,hf' y⟩
  have hi : Function.Injective g := by
    intro y v he
    obtain ⟨x,hx,hx'⟩ := hf y
    obtain ⟨u,hu,hu'⟩ := hf v
    have hh := idx ((mem_dl hC _).mpr hx'.2.2.1) ((mem_dl hC _).mpr hu'.2.2.1)
      (show pos C.dropLast (f y) = pos C.dropLast (f v) from congrArg Subtype.val he)
    rw [hh] at hx'
    exact Subtype.ext ((hw' _ y.2).unique (hw' _ v.2) h hc hC hs hlen hx hu hx' hu')
  have hle : W.card ≤ J.card := by simpa using Fintype.card_le_of_injective _ hi
  omega

lemma escalate (hG : simple_graph_is_k_connected G k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hk : 7*(q+1)^2 ≤ k) : (q+2)*(k-q) ≤ C.length := by
  induction q with
  | zero =>
    exact iterate (by norm_num at hk; omega) hG hC hmax h.1
      (op3440_longest_cycle_length_le_longest_path_length_add_one G P h.2 C hC)
      hs ht (Nat.zero_le _) (by omega)
  | succ q ih =>
    have hk' : q+2 ≤ k := by nlinarith
    have hl := ih (by nlinarith)
    by_contra! hn
    have hc := short_cycle hG (by omega) (by omega : q+1 < k) hC hmax hn
    have hlen := detour_strict (by omega) hG hC hmax h hs ht
    obtain ⟨x,Q,hq',hx,hm⟩ := raise_end hG hk h hc hs ht (by simpa using hl.trans hlen) (by omega)
    have hs' : ∀ v, v ∈ S ↔ v ∈ Q.reverse.support ∧ v ∈ C.support := by
      simp only [support_reverse,List.mem_reverse,hm,hs,implies_true]
    have hlen' := detour_strict (by omega) hG hC hmax hq'.rev hs' ht
    obtain ⟨z,R,hr,hz,hm'⟩ := raise_end hG hk hq'.rev hc hs' ht (by simpa using hl.trans hlen') (by omega)
    exact bound_broken hG hk hC hmax hr hc (fun v => (hs' v).trans
      (and_congr_left fun _ => (hm' v).symm)) ht (by simpa using hl) (by omega) hz hx
end OP3440.Fans

theorem op3440_mixed_intersection_superlinear_order {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (q : ℕ) (hq : 7*(q+1)^2 ≤ k)
    (hn : Fintype.card V + k < 2*((q+2)*(k-q))+2) :
    k ≤ {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
  classical
  by_contra! ht
  let S : Finset V := P.support.toFinset ∩ C.support.toFinset
  have hS : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have heq : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [hS]
  rw [heq] at ht
  have hf := OP3440.Fans.escalate (P := P) hG hC hCmax ⟨hP,hPmax⟩ hS ht hq
  have hp := OP3440.Fans.detour_strict (P := P) (by omega) hG hC hCmax ⟨hP,hPmax⟩ hS ht
  have h0 := OP3440.Fans.union_count hP hC hS
  omega
