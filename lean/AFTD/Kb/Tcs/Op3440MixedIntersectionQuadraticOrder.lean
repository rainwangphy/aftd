import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionSuperlinearOrder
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
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.NatSegment

/-!
# op3440_mixed_intersection_quadratic_order

Topic: graphs   Node: 8eab09a05249

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1. Strengthens op3440_mixed_intersection_superlinear_order to quadratic order. Compare the linear order bounds for two cycles or two paths in arXiv:2611.07145.

Let k ≥ 2 and q ≥ 0 be integers satisfying 10000(q+1) ≤ k. In a finite simple k-connected graph G with n vertices such that n+k < 2(q+2)(k−q)+2, any longest simple path and any longest simple cycle share at least k vertices. Both lengths are maximized over all endpoints or basepoints respectively.
-/

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {r : ℕ}

def Label (P : G.Walk a b) (C : G.Walk c c) (x y : V) :=
  x ∈ P.support ∧ x ∉ C.support ∧ y ∈ P.support ∧ y ∈ C.support ∧ pos P x < pos P y ∧
    ∀ v ∈ P.support, v ∈ C.support → pos P x < pos P v → pos P y ≤ pos P v

lemma segment (h : P.IsPath) (hi : i ≤ j) (hj : j ≤ P.length) :
    ∃ l : G.Walk (P.getVert i) (P.getVert j), l.IsPath ∧ l.length+i=j ∧
      ∀ v ∈ l.support, v ∈ P.support ∧ i ≤ pos P v ∧ pos P v ≤ j := by
  have h1 := pos_get h i
  have h2 := pos_get h j
  obtain ⟨l,hl,he,hs⟩ := slice h (P.getVert_mem_support i) (P.getVert_mem_support j) (by omega)
  refine ⟨l,hl,by omega,?_⟩
  intro v hv
  obtain ⟨hv',h3,h4⟩ := hs _ hv
  exact ⟨hv',by omega,by omega⟩

def Back (P : G.Walk a b) (y : V) := P.getVert (pos P y - 1)

lemma label_nearest (h : P.IsPath) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hv : v ∈ P.support) (hn : v ∉ C.support) :
    (P.length < pos P v + q ∧ Out C v b) ∨
    ∃ y ∈ S, Label P C v y ∧ pos P y ≤ pos P v + q ∧ Out C v (Back P y) := by
  classical
  let D := S.filter (fun y => pos P v < pos P y)
  by_cases hh : D.Nonempty
  · obtain ⟨y,hy,hmin⟩ := exists_min_image D (pos P) hh
    obtain ⟨hys,hlt⟩ := mem_filter.mp hy
    have hyp := ((hs _).mp hys).1
    have hyb := pos_lt _ hyp
    have hpos : pos P (Back P y) = pos P y-1 := by unfold Back; rw [pos_get h]; omega
    have hmem : Back P y ∈ P.support := P.getVert_mem_support _
    obtain ⟨l,hp,h1,h2⟩ := slice h hv hmem (by omega)
    have ho : ∀ u ∈ l.support, u ∉ C.support := by
      intro u hu hu'
      obtain ⟨hp,h1,h2⟩ := h2 _ hu
      have hne : pos P v ≠ pos P u := fun e => hn ((idx hv hp e).symm ▸ hu')
      have := hmin u (mem_filter.mpr ⟨(hs _).mpr ⟨hp,hu'⟩,by omega⟩)
      omega
    have := hc _ hp ho
    exact .inr ⟨_,hys,⟨hv,hn,hyp,((hs _).mp hys).2,hlt,
      fun u hu hu' he => hmin _ (mem_filter.mpr ⟨(hs _).mpr ⟨hu,hu'⟩,he⟩)⟩,by omega,l,ho⟩
  obtain ⟨l,hp,h1,h2⟩ := slice h hv P.end_mem_support
    (by rw [pos_last h]; have := pos_lt _ hv; omega)
  have ho : ∀ u ∈ l.support, u ∉ C.support := by
    intro u hu hu'
    obtain ⟨hp,h1,h2⟩ := h2 _ hu
    have hne : pos P v ≠ pos P u := fun e => hn ((idx hv hp e).symm ▸ hu')
    exact hh ⟨u,mem_filter.mpr ⟨(hs _).mpr ⟨hp,hu'⟩,by omega⟩⟩
  have := hc _ hp ho
  rw [pos_last h] at h1
  exact .inl ⟨by omega,l,ho⟩

lemma Label.full (hv : Label P C v y) (hl : pos P v+r ≤ pos P y) (hr : r < pos P y) :
    Full P C r y := by
  obtain ⟨hp,hn,hy,hy',hlt,hh⟩ := hv
  refine ⟨hy,hy',hr,?_⟩
  rintro u ⟨h1,h2,h3⟩ hu
  have hne : pos P v ≠ pos P u := fun e => hn ((idx hp h1 e).symm ▸ hu)
  exact h2.not_ge (hh _ h1 hu (by omega))

lemma many_long (h : P.IsPath) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hq : q ≤ k) (hl : (q+1)*(k-(q-1)) ≤ P.length) (hlo : 1 ≤ q)
    (hr : r ≤ q) (hr' : 4*r ≤ 3*q+3) :
    ∃ F : Finset V, k ≤ F.card + 20*q ∧ ∀ y, y ∈ F ↔ Full P C r y := by
  classical
  let F := S.filter (Full P C r)
  let U := S \ F
  have hf : ∀ v, v ∈ F ↔ Full P C r v := fun v =>
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(hs _).mpr ⟨h.1,h.2.1⟩,h⟩⟩
  have hfs : F ⊆ S := filter_subset _ _
  let J := Ico (P.length+1-q) (P.length+1)
  have hsub : P.support.toFinset ⊆ S ∪ J.image P.getVert ∪
      (F.biUnion fun v => (Window P q v).toFinset) ∪
      (U.biUnion fun v => (Window P r v).toFinset) := by
    intro v hv
    have hv := List.mem_toFinset.mp hv
    by_cases hvc : v ∈ C.support
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ ((hs _).mpr ⟨hv,hvc⟩)))
    rcases label_nearest h hc hs hv hvc with ⟨he,_⟩|⟨y,hy,hv',he,_⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨pos P v,mem_Ico.mpr ⟨by omega,pos_lt _ hv⟩,P.getVert_support_idxOf hv⟩)))
    by_cases hy' : y ∈ F
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨y,hy',Set.mem_toFinset.mpr
        ⟨hv,hv'.2.2.2.2.1,he⟩⟩))
    have hle : pos P y ≤ pos P v+r := by
      by_contra! hn
      exact hy' ((hf _).mpr (hv'.full (by omega) (by omega)))
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hy,hy'⟩,
      Set.mem_toFinset.mpr ⟨hv,hv'.2.2.2.2.1,hle⟩⟩)
  have hbound (A : Finset V) (d : ℕ) :
      (A.biUnion fun v => (Window P d v).toFinset).card ≤ A.card*d := by
    have h0 : (A.biUnion fun v => (Window P d v).toFinset).card ≤ ∑ _v ∈ A, d :=
      card_biUnion_le.trans (sum_le_sum fun v _ => window_size P d v)
    simpa using h0
  have hj : J.card ≤ q := by unfold J; rw [Nat.card_Ico]; omega
  have h1 : P.support.toFinset.card ≤ S.card+q+F.card*q+U.card*r :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add le_rfl (card_image_le.trans hj))) (hbound F q))) (hbound U r)))
  rw [List.toFinset_card_of_nodup h.support_nodup,length_support] at h1
  have h2 : U.card+F.card=S.card := card_sdiff_add_card_eq_card hfs
  have h3 := congrArg ((q+1)*·) (show k-(q-1)+q=k+1 by omega)
  have h4 : k ≤ S.card + q := by
    have := Nat.mul_le_mul_left U.card hr
    by_contra! hn
    nlinarith [Nat.mul_le_mul_left (q+1) hn.le]
  refine ⟨F,?_,hf⟩
  have h5 : U.card ≤ 19*q := by
    by_cases hq' : q < 6
    · have h6 : k ≤ F.card + (q+1)^2 := by
        obtain ⟨A,hA,hA'⟩ := full_many h hc hs ht hq hl hlo
        have hsub : A ⊆ F := by
          intro y hy
          obtain ⟨hy1,hy2,hy3,hy4⟩ := (hA' _).mp hy
          exact (hf _).mpr ⟨hy1,hy2,by omega,fun v hv => hy4 _
            ⟨hv.1,hv.2.1,by have := hv.2.2; omega⟩⟩
        have := card_le_card hsub
        omega
      interval_cases q <;> omega
    by_contra! hn
    have h6 := Nat.mul_le_mul_left U.card hr'
    have h7 := Nat.mul_le_mul_left (q+1) ht
    have h8 := Nat.mul_le_mul_right (q-3) hn.le
    have h9 := congrArg (U.card*·) (show q-3+3=q by omega)
    have h10 := congrArg ((19*q)*·) (show q-3+3=q by omega)
    have h11 : 6 ≤ q := by omega
    nlinarith [Nat.mul_le_mul_left q h11]
  omega
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {r : ℕ}

lemma edge_of_site (h : P.IsPath) (hy : y ∈ P.support) (h1 : 0 < pos P y) :
    pos P (Back P y) + 1 = pos P y := by
  have h2 := pos_lt _ hy
  unfold Back
  rw [pos_get h]
  omega

lemma tip_far (h : P.IsPath) (hy : Full P C r y) (hr : 1 ≤ r) :
    ∃ u, ∃ l : G.Walk (Back P y) u, l.IsPath ∧ l.length+1=r ∧
      ∀ x ∈ l.support, x ∈ Window P r y := by
  have h0 := hy.2.2.1
  have h1 := pos_lt _ hy.1
  have h2 := edge_of_site h hy.1 (by omega)
  have h3 : pos P (P.getVert (pos P y-r)) = pos P y-r := by rw [pos_get h]; omega
  have hx : Back P y ∈ Window P r y := ⟨P.getVert_mem_support _,by omega,by omega⟩
  have hv : P.getVert (pos P y-r) ∈ Window P r y := ⟨P.getVert_mem_support _,by omega,by omega⟩
  obtain ⟨l,hp,ho,hl⟩ := window_path h hx hv
  exact ⟨_,l,hp,by unfold Rect.dist at hl; omega,ho⟩

lemma two_tips (h : P.IsPath) (hc : Short C q) (hr : q < 2*r)
    (hy : Full P C r y) (hz : Full P C r z) (hx : x ∉ C.support)
    (hy' : x ∉ Window P r y) (hz' : x ∉ Window P r z)
    (ey : G.Adj x (Back P y)) (ez : G.Adj x (Back P z)) : y = z := by
  by_contra hn
  obtain ⟨u,l,hp,hl,ho⟩ := tip_far h hy (by omega)
  obtain ⟨v,t,ht,ht',ht''⟩ := tip_far h hz (by omega)
  have h1 := (cons_isPath_iff ey l).mpr ⟨hp,fun h => hy' (ho _ h)⟩
  have h2 := (cons_isPath_iff ez t).mpr ⟨ht,fun h => hz' (ht'' _ h)⟩
  have h3 := join h1.reverse h2 (by
    intro w hw hw'
    rw [support_reverse,List.mem_reverse] at hw
    by_contra e
    exact hn (window_unique hy hz (ho _ ((List.mem_cons.mp hw).resolve_left e))
      (ht'' _ ((List.mem_cons.mp hw').resolve_left e))))
  have := hc _ h3 (by
    intro w hw
    simp only [mem_support_append_iff,support_reverse,List.mem_reverse,support_cons,List.mem_cons] at hw
    rcases hw with (h|h)|(h|h)
    · exact h.symm ▸ hx
    · exact hy.2.2.2 _ (ho _ h)
    · exact h.symm ▸ hx
    · exact hz.2.2.2 _ (ht'' _ h))
  rw [length_append,length_reverse,length_cons,length_cons] at this
  omega

open scoped Classical in
lemma tip_count (h : P.IsPath) (hc : Short C q) (hr : q < 2*r)
    {F : Finset V} (hf : ∀ y ∈ F, Full P C r y) (hx : x ∉ C.support) :
    (F.filter (fun y => G.Adj x (Back P y))).card ≤ 2 := by
  classical
  let A := F.filter (fun y => G.Adj x (Back P y))
  let U := A.filter fun y => x ∈ Window P r y
  have h1 : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact window_unique (hf _ (mem_filter.mp hy).1) (hf _ (mem_filter.mp hz).1) hy' hz'
  have h2 : (A \ U).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact two_tips h hc hr (hf _ (mem_filter.mp hy).1) (hf _ (mem_filter.mp hz).1) hx
      (fun h => hy' (mem_filter.mpr ⟨hy,h⟩)) (fun h => hz' (mem_filter.mpr ⟨hz,h⟩))
      (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have : A.card ≤ (A \ U).card + U.card := card_le_card_sdiff_add_card
  change A.card ≤ _
  omega

lemma fringe (h : P.IsPath) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hq : q ≤ k) (hl : (q+1)*(k-(q-1)) ≤ P.length) (hlo : 1 ≤ q) (hx : x ∉ C.support) :
    ∃ B : Finset V, B.card ≤ 20*q+2 ∧ ∀ y ∈ S, G.Adj x (Back P y) → Back P y ∈ B := by
  classical
  obtain ⟨F,hf,hf'⟩ := many_long h hc hs ht hq hl hlo (r := q/2+1) (by omega) (by omega)
  have hh := tip_count h hc (by omega : q < 2*(q/2+1)) (F := F)
    (fun y hy => (hf' _).mp hy) hx
  let A := F.filter (fun y => G.Adj x (Back P y))
  have hfs : F ⊆ S := fun v hv => (hs _).mpr ⟨((hf' _).mp hv).1,((hf' _).mp hv).2.1⟩
  have hb : (S \ F).card ≤ 20*q := by rw [card_sdiff_of_subset hfs]; omega
  refine ⟨((S \ F) ∪ A).image (Back P),card_image_le.trans ((card_union_le _ _).trans
    (Nat.add_le_add hb hh)),?_⟩
  intro y hy he
  apply mem_image_of_mem
  by_cases hy' : y ∈ F
  · exact mem_union_right _ (mem_filter.mpr ⟨hy',he⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hy,hy'⟩)
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c x y z : V}
  {P : G.Walk a b} {C : G.Walk c c} {k : ℕ} {S : Finset V}

lemma swing (h : Detour P) (hy : G.Adj a y) :
    ∃ (x : V) (Q : G.Walk x b), Detour Q ∧ Q.length = P.length ∧
      (∀ v, v ∈ Q.support ↔ v ∈ P.support) ∧ pos P x + 1 = pos P y ∧ s(x,y) ∈ P.edges ∧
      ∀ u v, s(u,v) ∈ Q.edges → s(u,v) ∈ P.edges ∨ s(u,v) = s(a,y) := by
  obtain ⟨l,q,rfl⟩ := mem_support_iff_exists_append.mp (h.closed y hy)
  obtain ⟨x,e,p,he⟩ := exists_eq_cons_of_ne hy.ne.symm l.reverse
  have he' : l = p.reverse.append e.symm.toWalk := by
    rw [← reverse_reverse l,he,reverse_cons]
  subst l
  have he : (p.reverse.append e.symm.toWalk).append q = p.reverse.append (cons e.symm q) :=
    (append_assoc ..).symm
  rw [he] at h ⊢
  let r := p.reverse
  have hd : r.support.Disjoint q.support := by
    intro v hv hw
    have hn : v ≠ x := fun h' =>
      ((cons_isPath_iff e.symm q).mp h.1.of_append_right).2 (h' ▸ hw)
    exact h.1.ne_of_mem_support_of_append hn hv (List.mem_cons_of_mem _ hw) rfl
  have hq : (cons hy q).IsPath :=
    (cons_isPath_iff ..).mpr ⟨((cons_isPath_iff ..).mp h.1.of_append_right).1,hd r.start_mem_support⟩
  have ht : (r.reverse.append (cons hy q)).IsPath := by
    apply join (show r.IsPath from h.1.of_append_left).reverse hq
    intro v hv hw
    rw [support_reverse,List.mem_reverse] at hv
    exact (List.mem_cons.mp hw).resolve_right (hd hv)
  have hl : (r.reverse.append (cons hy q)).length = (r.append (cons e.symm q)).length := by simp
  have hx := pos_prefix r (cons e.symm q) h.1.of_append_left
  have hy' : pos (r.append (cons e.symm q)) y = r.length + 1 := by
    have hs : ((r.append e.symm.toWalk).append q).IsPath := by rw [he]; exact h.1
    have := pos_prefix _ q hs.of_append_left
    rw [show (r.append e.symm.toWalk).append q = _ from he] at this
    simpa using this
  refine ⟨x,_,h.change ht hl.symm,hl,?_,(congrArg (· + 1) hx).trans hy'.symm,?_,?_⟩
  · intro v
    change v ∈ (r.reverse.append (cons hy q)).support ↔ v ∈ (r.append (cons e.symm q)).support
    simp only [mem_support_append_iff,support_reverse,List.mem_reverse,support_cons,List.mem_cons]
    have := r.start_mem_support
    have := r.end_mem_support
    grind
  · simp
  · intro u v h
    change s(u,v) ∈ (r.reverse.append (cons hy q)).edges at h
    change s(u,v) ∈ (r.append (cons e.symm q)).edges ∨ _
    simp only [edges_append,edges_reverse,List.mem_reverse,List.mem_append,edges_cons,List.mem_cons] at h ⊢
    tauto
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

def Pool (P : G.Walk a b) (F : Finset V) : Finset V :=
  F ∪ (F.image (Back P)) ∪ (F.image (Back P.reverse))

lemma pool_near (h : P.IsPath) {F : Finset V} (hx : x ∈ F)
    (he : s(x,y) ∈ P.edges) : y ∈ Pool P F := by
  obtain ⟨i,hi,he⟩ := (mk_mem_edges_iff_exists P).mp he
  rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
  · subst x y
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨_,hx,?_⟩
    have := reflected h (P.getVert_mem_support i)
    rw [pos_get h] at this
    unfold Back
    rw [getVert_reverse,show P.length - (pos P.reverse (P.getVert i)-1) = i+1 by omega]
  subst x y
  exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hx,by
    unfold Back; rw [pos_get h,show min (i+1) P.length-1 = i by omega]⟩))

lemma pool_mono {F U : Finset V} (P : G.Walk a b) (hf : F ⊆ U) : Pool P F ⊆ Pool P U :=
  union_subset_union (union_subset_union hf (image_mono _ hf)) (image_mono _ hf)

def Group (P : G.Walk a b) (C : G.Walk c c) (F : Finset V) : Prop :=
  ∀ x ∈ F, x ∉ C.support ∧ ∃ Q : G.Walk x b, Detour Q ∧
    (∀ v, v ∈ Q.support ↔ v ∈ P.support) ∧
    ∀ u v, s(u,v) ∈ Q.edges → s(u,v) ∈ P.edges ∨ u ∈ Pool P F ∧ v ∈ Pool P F

lemma group_closed (h : Detour P) (ha : a ∉ C.support) :
    ∃ F : Finset V, F.Nonempty ∧ Group P C F ∧
    ∀ x ∈ F, ∃ Q : G.Walk x b, Detour Q ∧ (∀ v, v ∈ Q.support ↔ v ∈ P.support) ∧
    ∀ y, G.Adj x y → y ∉ C.support → y ∉ Pool P F →
      ∃ u ∈ Q.support, u ∈ C.support ∧ y = Back Q.reverse u := by
  classical
  let D := (univ : Finset (Finset V)).filter (fun F => a ∈ F ∧ Group P C F)
  have hd : {a} ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,?_⟩
    intro x hx
    rw [mem_singleton] at hx
    subst x
    exact ⟨ha,P,h,fun _ => Iff.rfl,fun _ _ h => .inl h⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image D card ⟨_,hd⟩
  obtain ⟨ha,hf⟩ := (mem_filter.mp hF).2
  refine ⟨F,⟨_,ha⟩,hf,?_⟩
  intro x hx
  obtain ⟨_,Q,hq,hs,he⟩ := hf x hx
  refine ⟨Q,hq,hs,?_⟩
  intro y hy hy' hn
  obtain ⟨u,R,hr,_,hm,hpos,he',hr'⟩ := swing hq hy
  have hu : u ∈ Q.support := (hm _).mp R.start_mem_support
  have hback : y = Back Q.reverse u := by
    have h1 := reflected hq.1 hu
    have h2 := pos_lt _ (hq.closed _ hy)
    unfold Back
    rw [getVert_reverse,show Q.length - (pos Q.reverse u - 1) = pos Q y by omega]
    exact (Q.getVert_support_idxOf (hq.closed _ hy)).symm
  by_cases hu' : u ∈ C.support
  · exact ⟨_,hu,hu',hback⟩
  have h0 : s(u,y) ∈ P.edges := (he u y he').resolve_right (fun h => hn h.2)
  have hne : u ∉ F := fun hu => hn (pool_near h.1 hu h0)
  let U := insert u F
  have hut : u ∈ U := mem_insert_self ..
  have hxu : x ∈ Pool P U := mem_union_left _ (mem_union_left _ (mem_insert_of_mem hx))
  have hyu := pool_near h.1 hut h0
  have hFU : F ⊆ U := subset_insert ..
  have hmo := pool_mono P hFU
  have hh : U ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _,hFU ha,?_⟩
    intro t ht
    rcases mem_insert.mp ht with hh|hh
    · subst t
      refine ⟨hu',R,hr,fun v => (hm _).trans (hs _),?_⟩
      intro r s he1
      rcases hr' r s he1 with he2|he2
      · exact (he r s he2).imp id (fun h => ⟨hmo h.1,hmo h.2⟩)
      rcases Sym2.eq_iff.mp he2 with ⟨e1,e2⟩|⟨e1,e2⟩
      · exact .inr ⟨e1.symm ▸ hxu,e2.symm ▸ hyu⟩
      · exact .inr ⟨e1.symm ▸ hyu,e2.symm ▸ hxu⟩
    obtain ⟨ht',W,hw,hm,hw'⟩ := hf _ hh
    exact ⟨ht',W,hw,hm,fun _ _ h1 => (hw' _ _ h1).imp id (fun h => ⟨hmo h.1,hmo h.2⟩)⟩
  have := hmax U hh
  unfold U at this
  rw [card_insert_of_notMem hne] at this
  omega
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

open Linear

def Rich (G : SimpleGraph V) (S : Finset V) (q : ℕ) (x : V) :=
  ∃ A : Finset V, A.card ≤ 100*q ∧ ∀ v ∈ S, v ∉ A → G.Adj x v

lemma rich_of (hG : simple_graph_is_k_connected G k)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hx : ClosedAt P x) (T : Finset V) (ht' : T.card ≤ 100*q)
    (hn : ∀ v, G.Adj x v → v ∉ C.support → v ∈ T) : Rich G S q x := by
  classical
  let A := S.filter (fun v => ¬ G.Adj x v)
  have h0 : univ.filter (G.Adj x) ⊆ (S \ A) ∪ T := by
    intro v hv
    have he := (mem_filter.mp hv).2
    by_cases h : v ∈ C.support
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(hs _).mpr ⟨hx _ he,h⟩,fun h => (mem_filter.mp h).2 he⟩)
    exact mem_union_right _ (hn v he h)
  have h1 := ((min_deg hG x).trans (card_le_card h0)).trans (card_union_le _ _)
  have ha : A ⊆ S := filter_subset _ _
  have := card_le_card ha
  rw [card_sdiff_of_subset ha] at h1
  exact ⟨A,by omega,fun v hv hn => Classical.byContradiction (fun h => hn (mem_filter.mpr ⟨hv,h⟩))⟩

lemma rich_end (hG : simple_graph_is_k_connected G k)
    (h : Detour P) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hq : q ≤ k) (hl : (q+1)*(k-(q-1)) ≤ P.length) (hlo : 1 ≤ q) :
    ∃ (x : V) (Q : G.Walk x b), Detour Q ∧ Rich G S q x ∧
      ∀ v, v ∈ Q.support ↔ v ∈ P.support := by
  classical
  obtain ⟨u,R,hr,_,hu,hp⟩ := detour_out hG h hs ht
  obtain ⟨F,hF,hf,hsw⟩ := group_closed hr hu
  let W := (Pool R F).filter (fun x => x ∉ C.support)
  have hw : W.card ≤ 3*F.card := by
    have h0 := card_filter_le (Pool R F) (fun x => x ∉ C.support)
    have h1 : (F.image (Back R)).card ≤ F.card := card_image_le
    have h2 : (F.image (Back R.reverse)).card ≤ F.card := card_image_le
    have h3 := card_union_le F (F.image (Back R))
    have h4 := card_union_le (F ∪ F.image (Back R)) (F.image (Back R.reverse))
    unfold W
    unfold Pool at h0 ⊢
    omega
  have hf' : F ⊆ W := fun v hv => mem_filter.mpr
    ⟨mem_union_left _ (mem_union_left _ hv),(hf _ hv).1⟩
  have hdeg := degree_bound (G := G) (T := {v | v ∉ C.support}) (d := q) W
    (fun _ h => (mem_filter.mp h).2) (by
      rintro n ⟨a,b,p,hp,_,ho,rfl⟩
      have := hc _ hp ho
      omega)
  have he : ∃ x ∈ F, degreeOn G W x ≤ 6*q := by
    by_contra! hn
    have h1 : ∑ _x ∈ F, 6*q < ∑ x ∈ F, degreeOn G W x :=
      sum_lt_sum_of_nonempty hF hn
    have h2 := sum_le_sum_of_subset (f := degreeOn G W) hf'
    rw [sum_const,nsmul_eq_mul] at h1
    nlinarith [Nat.mul_le_mul_left (2*q) hw]
  obtain ⟨x,hx,hdeg'⟩ := he
  obtain ⟨Q,hQ,hQ',hnear⟩ := hsw x hx
  have heq := le_antisymm (h.2 _ _ _ hQ.1) (hQ.2 _ _ _ h.1)
  have hv : ∀ v, v ∈ Q.support ↔ v ∈ P.support := fun v => (hQ' _).trans (hp _)
  have hs' : ∀ v, v ∈ S ↔ v ∈ Q.support ∧ v ∈ C.support := by simp only [hv,hs,implies_true]
  have hsr : ∀ v, v ∈ S ↔ v ∈ Q.reverse.support ∧ v ∈ C.support := by simpa using hs'
  obtain ⟨B,hB,hb⟩ := fringe hQ.rev.1 hc hsr ht hq (by rw [length_reverse,heq]; exact hl) hlo (hf _ hx).1
  refine ⟨_,Q,hQ,rich_of (P := Q) hG hs' ht hQ.closed ((W.filter (G.Adj x)) ∪ B)
    ((card_union_le _ _).trans ((Nat.add_le_add hdeg' hB).trans (by omega))) ?_,hv⟩
  intro v he hn
  by_cases h : v ∈ Pool R F
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h,hn⟩,he⟩)
  obtain ⟨u,hu,hu',he'⟩ := hnear _ he hn h
  subst v
  exact mem_union_right _ (hb u ((hs' _).mpr ⟨hu,hu'⟩) he)
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {r : ℕ}
def BestTip (P : G.Walk a b) (C : G.Walk c c) (S : Finset V) (r q : ℕ) (y : V) : Prop :=
  Full P C r y ∧ q < pos P y ∧ Rich G S q (Back P y) ∧ G.Adj a y ∧ G.Adj b y

lemma path_short (h : P.IsPath) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k) :
    P.length+1 ≤ k*(q+1) := by
  by_contra! hn
  obtain ⟨x,y,l,hp,he,ho⟩ := blank (S := S) (s := q) h
    ((Nat.mul_le_mul_right _ ht).trans hn.le)
  have := hc _ hp (fun _ hv hh => (ho _ hv).2 ((hs _).mpr ⟨(ho _ hv).1,hh⟩))
  omega

lemma good_sites (hG : simple_graph_is_k_connected G k)
    (h : Detour P) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hq : q ≤ k) (hl : (q+1)*(k-(q-1)) ≤ P.length) (hlo : 1 ≤ q)
    (ha : Rich G S q a) (hb : Rich G S q b) (he : r = q/2+1) :
    ∃ F : Finset V, k ≤ F.card + 222*q + k/20 ∧ ∀ y ∈ F, BestTip P C S r q y := by
  classical
  obtain ⟨F,hf,hf'⟩ := many_long h.1 hc hs ht hq hl hlo (r := r) (by omega) (by omega)
  have hfs : F ⊆ S := fun v hv => (hs _).mpr ⟨((hf' _).mp hv).1,((hf' _).mp hv).2.1⟩
  let T := P.support.toFinset.filter (fun x => x ∉ C.support)
  let D := fun y => T.filter (G.Adj (Back P y))
  let U := F.filter fun y => 100*q < (D y).card
  have hu : U.card ≤ k/20 := by
    have h1 : U.card*(100*q) ≤ ∑ y ∈ U, (D y).card := by
      rw [show U.card*(100*q) = ∑ _y ∈ U, 100*q by simp]
      exact sum_le_sum (fun _ hv => (mem_filter.mp hv).2.le)
    have h2 : ∑ y ∈ U, (D y).card ≤ T.card*2 := by
      simp only [D,Finset.card_filter]
      rw [sum_comm]
      have hh : T.card*2 = ∑ _x ∈ T, (2:ℕ) := by simp
      rw [hh]
      apply sum_le_sum
      intro x hx
      have := tip_count h.1 hc (by omega : q < 2*r) (F := U)
        (fun y hy => (hf' _).mp (mem_filter.mp hy).1) (mem_filter.mp hx).2
      simpa only [Finset.card_filter,adj_comm] using this
    have h3 : T.card ≤ k*(q+1) := by
      apply (card_filter_le _ _).trans
      rw [List.toFinset_card_of_nodup h.1.support_nodup,length_support]
      exact path_short h.1 hc hs ht
    by_contra! hn
    have h4 : k < U.card*20 := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_right h4 hlo,Nat.mul_le_mul_left k hlo]
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hb
  let J := (range (q+1)).image P.getVert
  have hj : J.card ≤ q+1 := card_image_le.trans (by rw [card_range])
  let M := U ∪ A ∪ B ∪ J
  have hm : M.card ≤ k/20 + 100*q+100*q+(q+1) :=
    (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hu hA)) hB)) hj)
  refine ⟨F \ M,?_,?_⟩
  · have : F.card ≤ (F \ M).card + M.card := card_le_card_sdiff_add_card
    omega
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  simp only [M,mem_union,not_or] at hn
  have hfull := (hf' _).mp hy
  have hp : q < pos P y := by
    by_contra! h'
    exact hn.2 (mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le h'),P.getVert_support_idxOf hfull.1⟩)
  have hadj := ha y (hfs hy) hn.1.1.2
  have hbk : Back P y ∈ P.support := P.getVert_mem_support _
  have h0 := edge_of_site h.1 hfull.1 (by omega)
  have ha0 := Access.turn h hadj hbk (by omega) (i := 0) (by omega)
  have hclosed := ha0.closed hbk
  refine ⟨hfull,hp,rich_of hG hs ht hclosed (D y) ?_ ?_,hadj,hb y (hfs hy) hn.1.2⟩
  · exact not_lt.mp (fun h => hn.1.1.1 (mem_filter.mpr ⟨hy,h⟩))
  exact fun _ he hh => mem_filter.mpr ⟨mem_filter.mpr
    ⟨List.mem_toFinset.mpr (hclosed _ he),hh⟩,he⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {r m L : ℕ}

def Run (P : G.Walk a b) (C : G.Walk c c) (m : ℕ) (y : V) :=
  Full P C m y ∧ Lead P m y ∈ C.support

lemma find_run (h : P.IsPath) (hc : Short C q) (hy : Full P C r y) (hl : q < pos P y) :
    ∃ m, r ≤ m ∧ m ≤ q ∧ Run P C m y := by
  classical
  obtain ⟨v,hv,hv',h1,h2⟩ := short_site h hc (j := pos P y-1)
    (by omega) (by have := pos_lt _ hy.1; omega)
  let D := P.support.toFinset.filter (fun v => v ∈ C.support ∧ pos P v < pos P y)
  have hvD : v ∈ D := mem_filter.mpr ⟨List.mem_toFinset.mpr hv,hv',by omega⟩
  obtain ⟨u,hu,hm⟩ := exists_max_image D (pos P) ⟨_,hvD⟩
  have := hm v hvD
  obtain ⟨hu,huc,huy⟩ := mem_filter.mp hu
  have hup := List.mem_toFinset.mp hu
  have h3 : pos P u + r < pos P y :=
    lt_of_not_ge (fun hn => hy.2.2.2 _ ⟨hup,huy,hn⟩ huc)
  let m := pos P y - (pos P u+1)
  have he : pos P u + m + 1 = pos P y := by unfold m; omega
  refine ⟨m,by omega,by omega,⟨hy.1,hy.2.1,by omega,?_⟩,?_⟩
  · rintro z ⟨hz,hz1,hz2⟩ hz'
    have := hm z (mem_filter.mpr ⟨List.mem_toFinset.mpr hz,hz',hz1⟩)
    omega
  unfold Lead
  rw [show pos P y-(m+1) = pos P u by omega,show P.getVert (pos P u) = u from P.getVert_support_idxOf hup]
  exact huc

lemma Run.rev (hy : Run P C m y) (h : P.IsPath) :
    Run P.reverse C m (Lead P m y) ∧ Lead P.reverse m (Lead P m y) = y := by
  have h1 := hy.1.before h
  have hx : Lead P m y ∈ P.support := P.getVert_mem_support _
  have h2 := reflected h hx
  have h3 := reflected h hy.1.1
  have he : Lead P.reverse m (Lead P m y) = y := by
    unfold Lead
    rw [getVert_reverse]
    have h4 := hy.1.2.2.1
    change P.getVert (P.length - (pos P.reverse (Lead P m y)-(m+1))) = y
    rw [show P.length - (pos P.reverse (Lead P m y)-(m+1)) = pos P y by omega]
    exact P.getVert_support_idxOf hy.1.1
  refine ⟨⟨⟨by simpa using hx,hy.2,by omega,?_⟩,by rw [he]; exact hy.1.2.1⟩,he⟩
  rintro v ⟨hv,hv1,hv2⟩ hc
  have hp : v ∈ P.support := by simpa using hv
  have := reflected h hp
  exact hy.1.2.2.2 _ ⟨hp,by omega,by omega⟩ hc

lemma run_inj (h : P.IsPath) (hy : Run P C m y) (hz : Run P C r z)
    (he : Lead P m y = Lead P r z) : y = z := by
  have h1 := hy.1.before h
  have h2 := hz.1.before h
  rw [he] at h1
  apply idx hy.1.1 hz.1.1
  rcases lt_trichotomy (pos P y) (pos P z) with h3|h3|h3
  · exact (hz.1.2.2.2 _ ⟨hy.1.1,h3,by omega⟩ hy.1.2.1).elim
  · exact h3
  exact (hy.1.2.2.2 _ ⟨hz.1.1,h3,by omega⟩ hz.1.2.1).elim

def Limit (C : G.Walk c c) (S : Finset V) (q L : ℕ) : Prop :=
  ∀ ⦃x y⦄ (l : G.Walk x y), l.IsPath → (∀ v ∈ l.support, v ∉ C.support) →
    Rich G S q x → Rich G S q y → l.length+1 ≤ L

def Regular (R : G.Walk c d) (S : Finset V) (L : ℕ) (y : V) : Prop :=
  L ≤ pos R y ∧ ∀ v ∈ S, pos R v < pos R y → pos R v + L < pos R y

lemma cap_chosen (h : P.IsPath) (hC : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hy : y ∈ S) (hl : Regular R S L y) (ha : Access P y m) : L ≤ m := by
  have hyr := ((hs _).mp hy).2
  have h0 := pos_lt _ hyr
  have h1 := hl.1
  let j := pos R y - L
  have h2 : pos R (R.getVert j) = j := by rw [pos_get hC.1]; unfold j; omega
  obtain ⟨l,hp,he,ho⟩ := slice hC.1 (R.getVert_mem_support j) hyr (by omega)
  have hl' := ha.limit ((hs _).mp hy).1 hp (by
    intro v hv hv'
    obtain ⟨hv,hv1,hv2⟩ := ho _ hv
    apply idx hv hyr
    by_contra hn
    have := hl.2 v ((hs _).mpr ⟨hv',hv⟩) (by omega)
    unfold j at *
    omega)
  unfold j at *
  omega
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L m r : ℕ} {B : Finset V}

def Spaced (R : G.Walk c d) (S B : Finset V) (L : ℕ) : Prop :=
  ∀ u ∈ S, u ∉ B → ∀ v ∈ S, v ∉ B → pos R u < pos R v → pos R u + L < pos R v

lemma model (hc : Short C q) (hr : Long R) (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (hs : ∀ v ∈ S, v ∈ R.support) :
    ∃ L ≤ q, Limit C S q L ∧ ∃ B : Finset V, B.card ≤ 200*q ∧ Spaced R S B L := by
  classical
  let D := (range (q+1)).filter (fun n => ∃ (x y : V) (l : G.Walk x y),
    l.IsPath ∧ (∀ v ∈ l.support, v ∉ C.support) ∧ Rich G S q x ∧ Rich G S q y ∧ l.length+1=n)
  have h0 : ∀ (x y : V) (l : G.Walk x y), l.IsPath → (∀ v ∈ l.support, v ∉ C.support) →
      Rich G S q x → Rich G S q y → l.length+1 ∈ D :=
    fun x y l hp ho hx hy => mem_filter.mpr ⟨mem_range.mpr (by have := hc _ hp ho; omega),
      x,y,l,hp,ho,hx,hy,rfl⟩
  by_cases hd : D.Nonempty
  · obtain ⟨L,hL,hl⟩ := exists_max_image D id hd
    obtain ⟨h1,x,y,l,hp,ho,hx,hy,h2⟩ := mem_filter.mp hL
    refine ⟨L,by have := mem_range.mp h1; omega,fun _ _ l hp ho hx hy => hl _ (h0 _ _ l hp ho hx hy),?_⟩
    obtain ⟨A,hA,ha⟩ := hx
    obtain ⟨B,hB,hb⟩ := hy
    refine ⟨A ∪ B,(card_union_le _ _).trans (by omega),?_⟩
    intro u hu hu' v hv hv' hlt
    have := stretch hr (hs _ hu) (hs _ hv) hlt hp (fun _ h h' => ho _ h ((he _).mp h'))
      (ha u hu (fun h => hu' (mem_union_left _ h))).symm
      (hb v hv (fun h => hv' (mem_union_right _ h)))
    omega
  exact ⟨0,Nat.zero_le _,fun _ _ l hp ho hx hy => (hd ⟨_,h0 _ _ l hp ho hx hy⟩).elim,
    ∅,by simp,fun _ _ _ _ _ _ h => by simpa using h⟩

lemma irregular (hr : R.IsPath) (hs : ∀ v ∈ S, v ∈ R.support)
    (hb : B.card ≤ 200*q) (hsp : Spaced R S B L) :
    ∃ E : Finset V, E.card ≤ 400*q+1 ∧ ∀ y ∈ S, y ∉ E → Regular R S L y := by
  classical
  let D := S.filter (fun y => y ∉ B ∧ ¬ Regular R S L y)
  let K := insert 0 (B.image (pos R))
  have hex : ∀ y : D, ∃ i ∈ K, i ≤ pos R y.val ∧ pos R y.val ≤ i+L := by
    intro y
    obtain ⟨hy,hyb,hn⟩ := mem_filter.mp y.2
    by_cases h : L ≤ pos R y.val
    · unfold Regular at hn
      push Not at hn
      obtain ⟨v,hv,hv',hh⟩ := hn h
      have hb : v ∈ B := Classical.byContradiction fun h => hh.not_gt (hsp _ hv h _ hy hyb hv')
      exact ⟨_,mem_insert_of_mem (mem_image_of_mem _ hb),hv'.le,hh⟩
    exact ⟨0,mem_insert_self ..,by omega,by omega⟩
  choose f hf h1 using hex
  let g : D → K := fun y => ⟨_,hf y⟩
  have hinj : Function.Injective g := by
    intro u v h
    have he : f u = f v := congrArg Subtype.val h
    obtain ⟨hu,hu',_⟩ := mem_filter.mp u.2
    obtain ⟨hv,hv',_⟩ := mem_filter.mp v.2
    obtain ⟨h2,h3⟩ := h1 u
    obtain ⟨h4,h5⟩ := h1 v
    apply Subtype.ext
    apply idx (hs _ hu) (hs _ hv)
    have := hsp _ hu hu' _ hv hv'
    have := hsp _ hv hv' _ hu hu'
    omega
  have hd : D.card ≤ K.card := by simpa using Fintype.card_le_of_injective _ hinj
  have hk : K.card ≤ 200*q+1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans hb))
  refine ⟨B ∪ D,(card_union_le _ _).trans (by omega),?_⟩
  intro y hy hn
  by_contra h
  exact hn (mem_union_right _ (mem_filter.mpr ⟨hy,fun h => hn (mem_union_left _ h),h⟩))

structure Bright (P : G.Walk a b) (C : G.Walk c c) (S : Finset V) (q L : ℕ) (y : V) : Prop where
  run : Run P C L y
  ar : G.Adj a y
  br : G.Adj b y
  al : G.Adj a (Lead P L y)
  bl : G.Adj b (Lead P L y)
  right : Rich G S q (Back P y)
  left : Rich G S q (Back P.reverse (Lead P L y))

lemma back_left (h : P.IsPath) (hy : Run P C m y) :
    pos P (Back P.reverse (Lead P m y))+m = pos P y := by
  have h1 := hy.1.before h
  have h2 := edge_of_site h.reverse (hy.rev h).1.1.1 (by have := (hy.rev h).1.1.2.2.1; omega)
  have h3 := reflected h (show Lead P m y ∈ P.support from P.getVert_mem_support _)
  have h4 := reflected h (show Back P.reverse (Lead P m y) ∈ P.support by
    rw [← List.mem_reverse,← support_reverse]; exact P.reverse.getVert_mem_support _)
  omega

lemma shine (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hlim : Limit C S q L) (hy : Run P C m y) (hm : 1 ≤ m)
    (hy' : y ∈ S) (hreg : Regular R S L y)
    (hg : BestTip P C S r q y) (hg' : BestTip P.reverse C S r q (Lead P m y)) :
    Bright P C S q L y := by
  obtain ⟨h1,_,h2,h3,h4⟩ := hg
  obtain ⟨_,_,h5,h6,h7⟩ := hg'
  have hv := hy.1.before h.1
  have hp : Lead P m y ∈ P.support := P.getVert_mem_support _
  have hl1 := reflected h.1 hp
  have hl2 := reflected h.1 h1.1
  have ha : Access P y m := by
    obtain ⟨u,v,Q,hq,hv',hl⟩ := Access.turn h.rev h6 (i := m)
      (show y ∈ P.reverse.support by simpa using h1.1) (by omega) (by omega)
    exact ⟨_,_,Q,hq,fun v => (hv' _).trans (by rw [support_reverse,List.mem_reverse]),hl⟩
  have hlo := cap_chosen h.1 hr hs hy' hreg ha
  have hR := edge_of_site h.1 h1.1 (by omega)
  have hL := back_left h.1 hy
  have hl' : Back P.reverse (Lead P m y) ∈ Window P m y :=
    ⟨by rw [← List.mem_reverse,← support_reverse]; exact P.reverse.getVert_mem_support _,by omega,by omega⟩
  have hr' : Back P y ∈ Window P m y := ⟨P.getVert_mem_support _,by omega,by omega⟩
  obtain ⟨l,hp,ho,hd⟩ := window_path h.1 hl' hr'
  have := hlim _ hp (fun _ h => hy.1.2.2.2 _ (ho _ h)) h5 h2
  unfold Rect.dist at hd
  have he : m = L := by omega
  subst L
  exact ⟨hy,h3,h4,h7,h6,h2,h5⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L r : ℕ}

lemma bright_supply (hG : simple_graph_is_k_connected G k)
    (h : Detour P) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hq : q ≤ k) (hl : (q+1)*(k-(q-1)) ≤ P.length) (hlo : 1 ≤ q)
    (ha : Rich G S q a) (hb : Rich G S q b) (hr : Long R)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support) (hlim : Limit C S q L)
    {E : Finset V} (hE : E.card ≤ 400*q+1) (he' : ∀ y ∈ S, y ∉ E → Regular R S L y) :
    ∃ W : Finset V, k ≤ W.card + 850*q + k/10 ∧
      ∀ y ∈ W, Bright P C S q L y ∧ 1 ≤ L := by
  classical
  let r := q/2+1
  have hs' : ∀ v, v ∈ S ↔ v ∈ P.reverse.support ∧ v ∈ C.support := by simpa using hs
  obtain ⟨A,hA,ha'⟩ := good_sites hG h hc hs ht hq hl hlo ha hb (r := r) rfl
  obtain ⟨B,hB,hb'⟩ := good_sites hG h.rev hc hs' ht hq
    (by rw [length_reverse]; exact hl) hlo hb ha (r := r) rfl
  have hbs : B ⊆ S := fun v hv => (hs' _).mpr
    ⟨(hb' _ hv).1.1,(hb' _ hv).1.2.1⟩
  have hex : ∀ y : A, ∃ m, r ≤ m ∧ m ≤ q ∧ Run P C m y.val :=
    fun y => find_run h.1 hc (ha' _ y.2).1 (ha' _ y.2).2.1
  choose m hm using hex
  let f := fun y : A => Lead P (m y) y.val
  let U : Finset A := univ.filter fun y => f y ∉ B
  have hU : U.card ≤ 222*q+k/20 := by
    have hi : Function.Injective f := by
      intro y v hv
      exact Subtype.ext (run_inj h.1 (hm y).2.2 (hm v).2.2 hv)
    have hsub : U.image f ⊆ S \ B := by
      intro v hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      exact mem_sdiff.mpr ⟨(hs _).mpr ⟨P.getVert_mem_support _,(hm y).2.2.2⟩,(mem_filter.mp hy).2⟩
    have := card_le_card hsub
    rw [card_image_of_injective _ hi,card_sdiff_of_subset hbs] at this
    omega
  let Z := U.image Subtype.val
  have hz : Z.card ≤ U.card := card_image_le
  have hsr : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support := by simp only [he,hs,implies_true]
  refine ⟨A \ (Z ∪ E),?_,?_⟩
  · have : A.card ≤ (A \ (Z ∪ E)).card + (Z ∪ E).card := card_le_card_sdiff_add_card
    have := card_union_le Z E
    omega
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  let t : A := ⟨y,hy⟩
  have hf : f t ∈ B := by
    by_contra hh
    exact hn (mem_union_left _ (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩))
  have hys := (hs y).mpr ⟨(ha' y hy).1.1,(ha' y hy).1.2.1⟩
  have hm1 : 1 ≤ m t := (show 1 ≤ r by unfold r; omega).trans (hm t).1
  have h0 := shine h hr hsr hlim (hm t).2.2 hm1 hys
    (he' _ hys (fun h => hn (mem_union_right _ h))) (ha' _ hy) (hb' _ hf)
  have hlen : m t = L := by
    have h1 := (hm t).2.2.1.before h.1
    have h2 := h0.run.1.before h.1
    have h3 := (hm t).2.2.2
    have h4 := h0.run.2
    by_contra hn
    rcases lt_or_gt_of_ne hn with h'|h'
    · exact h0.run.1.2.2.2 (Lead P (m t) t.val) ⟨P.getVert_mem_support _,by omega,by omega⟩ h3
    exact (hm t).2.2.1.2.2.2 (Lead P L t.val) ⟨P.getVert_mem_support _,by omega,by omega⟩ h4
  exact ⟨h0,by omega⟩

lemma rich_wing (h : P.IsPath) (hy : Bright P C S q L y) (hx : x ∈ Window P L y) :
    ∃ z, ∃ l : G.Walk x z, l.IsPath ∧ (∀ v ∈ l.support, v ∈ Window P L y) ∧
      L ≤ 2*l.length + 1 ∧ Rich G S q z := by
  obtain ⟨hm,hl,hl'⟩ := hx
  have hf := hy.run.1.2.2.1
  have h1 := edge_of_site h hy.run.1.1 (by omega)
  have h2 := back_left h hy.run
  have h3 : Back P y ∈ Window P L y := ⟨P.getVert_mem_support _,by omega,by omega⟩
  have h4 : Back P.reverse (Lead P L y) ∈ Window P L y :=
    ⟨by rw [← List.mem_reverse,← support_reverse]; exact P.reverse.getVert_mem_support _,by omega,by omega⟩
  by_cases he : L ≤ 2*(pos P (Back P y) - pos P x)+1
  · obtain ⟨l,hp,hs,hd⟩ := window_path h (show x ∈ Window P L y from ⟨hm,hl,hl'⟩) h3
    exact ⟨_,l,hp,hs,by unfold Rect.dist at hd; omega,hy.right⟩
  obtain ⟨l,hp,hs,hd⟩ := window_path h (show x ∈ Window P L y from ⟨hm,hl,hl'⟩) h4
  exact ⟨_,l,hp,hs,by unfold Rect.dist at hd; omega,hy.left⟩
lemma bright_unique (h : P.IsPath) (hc : Limit C S q i)
    (hy : Bright P C S q i y) (hz : Bright P C S q i z)
    (hx : x ∈ Window P i y) (hu : u ∈ Window P i z) (he : Out C x u) : y = z := by
  by_contra hn
  obtain ⟨p,hp⟩ := he
  obtain ⟨v,hv,w,hw,l,hs,hl,hn',ha,hb⟩ := time_to_hit (p := p) hx hu
    (fun _ _ h1 h2 => hn (window_unique hy.run.1 hz.run.1 h1 h2))
  obtain ⟨v',r,hr,hr',hr'',hr3⟩ := rich_wing h hy hv
  obtain ⟨w',t,ht,ht',ht'',ht3⟩ := rich_wing h hz hw
  have h1 := join hr.reverse hl (fun _ h1 h2 => ha _ h2
    (hr' _ (by simpa only [support_reverse,List.mem_reverse] using h1)))
  have h2 : ((r.reverse.append l).append t).IsPath := by
    apply join h1 ht
    intro m hm hm'
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hm
    rcases hm with h|h
    · exact (hn (window_unique hy.run.1 hz.run.1 (hr' _ h) (ht' _ hm'))).elim
    exact hb _ h (ht' _ hm')
  have h3 := hc _ h2 (by
    intro m hm
    rw [mem_support_append_iff,mem_support_append_iff,support_reverse,List.mem_reverse] at hm
    rcases hm with (h|h)|h
    · exact hy.run.1.2.2.2 _ (hr' _ h)
    · exact hp _ (hs h)
    · exact hz.run.1.2.2.2 _ (ht' _ h)) hr3 ht3
  have h4 : l.length ≠ 0 := fun he => hn' (eq_of_length_eq_zero he)
  rw [length_append,length_append,length_reverse] at h3
  omega

end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {E : Finset V}

def Slot (R : G.Walk c d) (S : Finset V) (z : V) (j : ℕ) : Prop :=
  pos R z < j ∧ ∀ v ∈ S, pos R z ≤ pos R v → j ≤ pos R v

lemma slot_of (h : Detour P) (hr : Long R)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hE : ∀ y ∈ S, y ∉ E → Regular R S L y)
    (hy : Ready P C L y) (hx : x ∈ Window P L y) (hz : Hook P C x z) :
    ∃ j ∈ insert (R.length+1) ((E ∩ S).image (pos R)), Slot R S z j := by
  classical
  have hz' := (he _).mpr hz.2.2.1
  have hb := pos_lt _ hz'
  have hall : ∀ v ∈ S, pos R z ≠ pos R v := fun v hv e =>
    hz.2.2.2.1 ((idx hz' ((he _).mpr ((hs _).mp hv).2) e).symm ▸ ((hs _).mp hv).1)
  let D := S.filter (fun v => pos R z ≤ pos R v)
  by_cases hd : D.Nonempty
  · obtain ⟨v,hv,hmin⟩ := exists_min_image D (pos R) hd
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    have hl : pos R z < pos R v := lt_of_le_of_ne hv' (hall v hv)
    have hmin' : ∀ t ∈ S, pos R z ≤ pos R t → pos R v ≤ pos R t :=
      fun t ht hh => hmin t (mem_filter.mpr ⟨ht,hh⟩)
    refine ⟨pos R v,mem_insert_of_mem (mem_image_of_mem _ (mem_inter.mpr ⟨?_,hv⟩)),hl,hmin'⟩
    by_contra hn
    obtain ⟨h1,h2⟩ := hE v hv hn
    obtain ⟨i,hi,ha⟩ := hy.exposed h hx
    have hvb := pos_lt _ ((he _).mpr ((hs _).mp hv).2)
    have h3 : pos R v ≤ pos R z+i := by
      by_contra! hen
      obtain ⟨u,hu,hu'⟩ := hz.radius ha hr.1 he hs (j := pos R z+i) (by omega) (by omega)
      have := hmin' u hu (by omega)
      omega
    obtain ⟨u,hu,hu'⟩ := hz.radius ha hr.1 he hs (j := pos R z-i) (by omega) (by omega)
    have := h2 u hu (by omega)
    omega
  exact ⟨_,mem_insert_self ..,hb,fun v hv h => (hd ⟨v,mem_filter.mpr ⟨hv,h⟩⟩).elim⟩

lemma cross_slot (hr : Long R) (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hx : Hook P C x z) (hu : Hook P C u w) (hn : ¬ Out C x u)
    (hz : Slot R S z j) (hw : Slot R S w j) :
    ∃ D : G.Walk u x, Shortcut P D ∧ 2 ≤ D.length ∧
      ∀ v ∈ D.support, v ∈ R.support → Slot R S v j := by
  obtain ⟨p,hp,hp',hp''⟩ := hx.2.2.2.2
  obtain ⟨r,hp1,hr',hr''⟩ := hu.2.2.2.2
  have hwr := (he _).mpr hu.2.2.1
  have hzr := (he _).mpr hx.2.2.1
  have hex : ∃ l : G.Walk w z, l.IsPath ∧ ∀ v ∈ l.support, v ∈ R.support ∧ Slot R S v j := by
    rcases le_total (pos R w) (pos R z) with hl|hl
    · obtain ⟨l,hl,_,ho⟩ := slice hr.1 hwr hzr hl
      refine ⟨_,hl,fun v hv => ⟨(ho _ hv).1,lt_of_le_of_lt (ho _ hv).2.2 hz.1,?_⟩⟩
      exact fun t ht hh => hw.2 _ ht ((ho _ hv).2.1.trans hh)
    obtain ⟨l,hl,_,ho⟩ := slice hr.1 hzr hwr hl
    refine ⟨_,hl.reverse,?_⟩
    intro v hv
    obtain ⟨hv,hv',hv''⟩ := ho v (by simpa only [support_reverse,List.mem_reverse] using hv)
    exact ⟨hv,lt_of_le_of_lt hv'' hw.1,fun t ht hh => hz.2 _ ht (hv'.trans hh)⟩
  obtain ⟨l,hl,hlo⟩ := hex
  have h1 := join hp1 hl (fun _ h1 h2 => hr'' _ h1 ((he _).mp (hlo _ h2).1))
  have h2 := join h1 hp.reverse (by
    intro v hv hv'
    rw [support_reverse,List.mem_reverse] at hv'
    rcases (mem_support_append_iff ..).mp hv with h|h
    · by_cases hvc : v ∈ C.support
      · exact hp'' _ hv' hvc
      have hn1 : v ≠ z := fun e => hvc (e.symm ▸ hx.2.2.1)
      have hn2 : v ≠ w := fun e => hvc (e.symm ▸ hu.2.2.1)
      exact (hn ((hook_out hx hp hp'' hv' hn1).trans (hook_out hu hp1 hr'' h hn2).symm)).elim
    exact hp'' _ hv' ((he _).mp (hlo _ h).1))
  refine ⟨_,⟨h2,?_⟩,?_,?_⟩
  · intro v hv hv'
    simp only [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    rcases hv with (h|h)|h
    · exact .inl (hr' _ h hv')
    · obtain ⟨h3,h4,h5⟩ := hlo _ h
      exact (h4.not_ge (h5 _ ((hs _).mpr ⟨hv',(he _).mp h3⟩) le_rfl)).elim
    exact .inr (hp' _ h hv')
  · have h3 : r.length ≠ 0 := fun e => hu.1 ((eq_of_length_eq_zero e).symm ▸ hu.2.2.1)
    have h4 : p.length ≠ 0 := fun e => hx.1 ((eq_of_length_eq_zero e).symm ▸ hx.2.2.1)
    rw [length_append,length_append,length_reverse]
    omega
  intro v hv hv'
  simp only [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
  rcases hv with (h|h)|h
  · exact (hr'' _ h ((he _).mp hv')).symm ▸ hw
  · exact (hlo _ h).2
  exact (hp'' _ h ((he _).mp hv')).symm ▸ hz
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {E : Finset V}

lemma avoid_slot (h : Detour P) (hr : Long R) (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hE : ∀ y ∈ S, y ∉ E → Regular R S L y)
    (hL : L+E.card+2 < S.card)
    (hj : j ∈ insert (R.length+1) ((E ∩ S).image (pos R)))
    {M : G.Walk x u} (hm : M.IsPath) (hm' : M.support ⊆ P.support)
    (hcost : P.length ≤ M.length + L)
    {D : G.Walk u x} (hd : Shortcut P D) (hd' : 2 ≤ D.length)
    (hs' : ∀ v ∈ D.support, v ∈ R.support → Slot R S v j) : False := by
  have hdj : M.support.tail.Disjoint D.support.tail := by
    intro t ht hu
    have h1 := List.mem_of_mem_tail ht
    have h2 := List.mem_of_mem_tail hu
    rcases hd.2 t h2 (hm' h1) with e|e
    · exact no_tail hd.1 (e ▸ hu)
    · exact no_tail hm (e ▸ ht)
  have hh := hm.isCycle_append hd.1 hdj (.inr hd')
  let U := P.support.toFinset \ M.support.toFinset
  have hu : U.card ≤ L := by
    have hsub : M.support.toFinset ⊆ P.support.toFinset :=
      fun _ hv => List.mem_toFinset.mpr (hm' (List.mem_toFinset.mp hv))
    unfold U
    rw [card_sdiff_of_subset hsub,List.toFinset_card_of_nodup hm.support_nodup,
      List.toFinset_card_of_nodup h.1.support_nodup,length_support,length_support]
    omega
  have hn : ¬ S ⊆ insert (R.getVert j) (E ∪ U) := by
    intro hn
    have h0 := (card_le_card hn).trans (card_insert_le _ _)
    have := card_union_le E U
    omega
  obtain ⟨v,hv,hn⟩ := not_subset.mp hn
  simp only [mem_insert,mem_union,not_or] at hn
  have hreg := hE _ hv hn.2.1
  have hvr := (he _).mpr ((hs _).mp hv).2
  have hvm : v ∈ M.support := by
    by_contra hn'
    exact hn.2.2 (mem_sdiff.mpr ⟨List.mem_toFinset.mpr ((hs _).mp hv).1,
      fun h => hn' (List.mem_toFinset.mp h)⟩)
  have hll := hreg.1
  obtain ⟨t,ht,ht',hl1,hl2⟩ := post_gap hh h hr.1 hvr
    (support_subset_support_append_left _ _ hvm) (Nat.sub_le (pos R v) L)
    (q := L) (by rw [length_append]; omega)
  have htn : t ∉ S := by
    intro hh
    have := hreg.2 _ hh (by omega)
    omega
  have hd0 : t ∈ D.support := ((mem_support_append_iff ..).mp ht').resolve_left
    (fun h => htn ((hs _).mpr ⟨hm' h,(he _).mp ht⟩))
  have h0 := hs' _ hd0 ht
  have h1 := h0.1
  have h2 := h0.2 _ hv (by omega)
  rcases mem_insert.mp hj with rfl|hj
  · have := pos_lt _ hvr
    omega
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
  have h3 := (mem_inter.mp hw).2
  have hne : pos R v ≠ pos R w := fun h => hn.2.1
    ((idx hvr ((he _).mpr ((hs _).mp h3).2) h).symm ▸ (mem_inter.mp hw).1)
  have := hreg.2 _ h3 (by omega)
  omega

lemma merge_runs (h : Detour P) (hy : Ready P C L y) (hv : Ready P C L v)
    (hx : x ∈ Window P L y) (hu : u ∈ Window P L v)
    (hle : pos P y < pos P v) :
    ∃ M : G.Walk x u, M.IsPath ∧ M.support ⊆ P.support ∧ P.length ≤ M.length+L := by
  obtain ⟨hxp,hlx,hrx⟩ := hx
  obtain ⟨hup,hlu,hru⟩ := hu
  have h2 : pos P y < pos P u := by
    by_contra! hn
    exact hv.full.2.2.2 y ⟨hy.full.1,hle,by omega⟩ hy.full.2.1
  by_cases h3 : pos P y + pos P v ≤ pos P x + pos P u + L + 1
  · obtain ⟨M,hm,hm',he⟩ := reconnect h hxp hy.full.1 hup hv.full.1 hlx h2 hlu hv.ar hy.br
    exact ⟨_,hm,hm',by omega⟩
  have h4 := hy.full.before h.1
  have h5 := hv.full.before h.1
  have hym : Lead P L y ∈ P.support := P.getVert_mem_support _
  have hvm : Lead P L v ∈ P.support := P.getVert_mem_support _
  have h6 : pos P y ≤ pos P (Lead P L v) := by
    by_contra! hn
    exact hv.full.2.2.2 y ⟨hy.full.1,hle,by omega⟩ hy.full.2.1
  have h7 := reflected h.1 hym
  have h8 := reflected h.1 hvm
  have h9 := reflected h.1 hxp
  have h10 := reflected h.1 hup
  obtain ⟨M,hm,hm',he⟩ := reconnect h.rev (show u ∈ P.reverse.support by simpa using hup)
    (show Lead P L v ∈ P.reverse.support by simpa using hvm)
    (show x ∈ P.reverse.support by simpa using hxp)
    (show Lead P L y ∈ P.reverse.support by simpa using hym)
    (by omega) (by omega) (by omega) hy.bl hv.al
  rw [length_reverse] at he
  exact ⟨_,hm.reverse,fun _ h => by simpa using hm' (by simpa using h),by rw [length_reverse]; omega⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {W E : Finset V}

lemma clean_supply (h : Detour P) (hc : Short C q) (hm : Limit C S q L)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hk : 10000*(q+1) ≤ k)
    (hw : k ≤ W.card + 850*q + k/10)
    (hb : ∀ y ∈ W, Bright P C S q L y ∧ 1 ≤ L) :
    ∃ F : Finset V, 400*q+2 < F.card ∧
      ∀ y ∈ F, Ready P C L y ∧ Bright P C S q L y ∧ 1 ≤ L := by
  classical
  let D := insert b ((S \ W).image (Back P))
  have hws : W ⊆ S := fun v hv =>
    (hs _).mpr ⟨(hb _ hv).1.run.1.1,(hb _ hv).1.run.1.2.1⟩
  have hd : D.card ≤ S.card - W.card + 1 := by
    have h0 := (card_insert_le b ((S \ W).image (Back P))).trans (Nat.succ_le_succ card_image_le)
    rwa [card_sdiff_of_subset hws] at h0
  let U := W.filter (fun y => ∃ x ∈ Window P L y, ∃ u ∈ D, Out C x u)
  have hu : U.card ≤ D.card := by
    have hex : ∀ y : U, ∃ u ∈ D, ∃ x ∈ Window P L y.val, Out C x u := by
      intro y
      obtain ⟨x,hx,v,hv,h⟩ := (mem_filter.mp y.2).2
      exact ⟨v,hv,x,hx,h⟩
    choose f hf1 hf2 using hex
    let g : U → D := fun y => ⟨f y,hf1 y⟩
    have hi : Function.Injective g := by
      intro y z h1
      obtain ⟨x,hx,h2⟩ := hf2 y
      obtain ⟨w,hw,h3⟩ := hf2 z
      have h4 : f y = f z := congrArg Subtype.val h1
      rw [h4] at h2
      exact Subtype.ext (bright_unique h.1 hm (hb _ (mem_filter.mp y.2).1).1
        (hb _ (mem_filter.mp z.2).1).1 hx hw (h2.trans h3.symm))
    simpa using Fintype.card_le_of_injective _ hi
  refine ⟨W \ U,?_,?_⟩
  · have : W.card ≤ (W \ U).card + U.card := card_le_card_sdiff_add_card
    omega
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  have hg := (hb _ hy).1
  refine ⟨⟨hg.run.1,hg.ar,hg.br,hg.al,hg.bl,?_⟩,hb _ hy⟩
  intro x hx v hv ho
  have hnot : ∀ u ∈ D, ¬ Out C v u := fun u hu huu =>
    hn (mem_filter.mpr ⟨hy,x,hx,u,hu,ho.trans huu⟩)
  rcases label_nearest h.1 hc hs hv ho.symm.left with ⟨_,h1⟩|⟨z,hz,h1,_,h2⟩
  · exact (hnot _ (mem_insert_self ..) h1).elim
  have hzw : z ∈ W := by
    by_contra hn
    exact hnot _ (mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨hz,hn⟩))) h2
  have hz' := (hb _ hzw).1
  have hvz : v ∈ Window P L z := by
    refine ⟨hv,h1.2.2.2.2.1,?_⟩
    have h0 := hz'.run.1.before h.1
    by_contra! hl
    have hne : pos P v ≠ pos P (Lead P L z) := fun he =>
      ho.symm.left ((idx hv (P.getVert_mem_support _) he).symm ▸ hz'.run.2)
    have := h1.2.2.2.2.2 (Lead P L z) (P.getVert_mem_support _) hz'.run.2 (by omega)
    omega
  have h0 := bright_unique h.1 hm hg hz' hx hvz ho
  rwa [h0]

lemma no_pair (h : Detour P) (hr : Long R) (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hE : ∀ y ∈ S, y ∉ E → Regular R S L y)
    (hL : L+E.card+2 < S.card) (hm : Limit C S q L)
    (hj : j ∈ insert (R.length+1) ((E ∩ S).image (pos R)))
    (hy : Ready P C L y ∧ Bright P C S q L y ∧ 1 ≤ L)
    (hv : Ready P C L v ∧ Bright P C S q L v ∧ 1 ≤ L)
    (hx : x ∈ Window P L y) (hu : u ∈ Window P L v)
    (ex : Hook P C x z) (eu : Hook P C u w)
    (hz : Slot R S z j) (hw : Slot R S w j) : y = v := by
  by_contra hn
  have hout : ¬ Out C x u := fun h' => hn (bright_unique h.1 hm hy.2.1 hv.2.1 hx hu h')
  obtain ⟨D,hd,hl,hs'⟩ := cross_slot hr he hs ex eu hout hz hw
  rcases lt_or_gt_of_ne (show pos P y ≠ pos P v from fun e => hn (idx hy.1.full.1 hv.1.full.1 e)) with h1|h1
  · obtain ⟨M,hp,hp',hc⟩ := merge_runs h hy.1 hv.1 hx hu h1
    exact avoid_slot h hr he hs hE hL hj hp hp' hc hd hl hs'
  obtain ⟨M,hp,hp',hc⟩ := merge_runs h hv.1 hy.1 hu hx h1
  exact avoid_slot h hr he hs hE hL hj hp hp' hc hd.rev (by simpa using hl)
    (fun _ h => hs' _ (by simpa using h))
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

lemma square_obstruction (hG : simple_graph_is_k_connected G k) (hk : 10000*(q+1) ≤ k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P) (hc : Short C q)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hl : (q+1)*(k-(q-1)) ≤ C.length) (hlo : 1 ≤ q)
    (ha : Rich G S q a) (hb : Rich G S q b) : False := by
  classical
  have he := length_dropLast_add_one hC.not_nil
  have hm := edge_max (adj_penultimate hC.not_nil) he (by
    have := op3440_k_connected_longest_cycle_length_gt G k (by omega) hG C hC hmax
    omega) hmax
  let R := C.dropLast
  have hr : Long R := ⟨hC.isPath_dropLast,hm⟩
  have hmem : ∀ v, v ∈ R.support ↔ v ∈ C.support := mem_dl hC
  have hsr : ∀ v ∈ S, v ∈ R.support := fun v hv => (hmem _).mpr ((hs _).mp hv).2
  obtain ⟨L,hL,hlim,B,hB,hsp⟩ := model hc hr hmem hsr
  obtain ⟨E,hE,hE'⟩ := irregular hr.1 hsr hB hsp
  have hl' := hl.trans (detour_strict (by omega) hG hC hmax h hs ht)
  obtain ⟨W,hw,hw'⟩ := bright_supply hG h hc hs ht (by omega) hl' hlo ha hb hr hmem hlim hE hE'
  have hsub : W ⊆ S := fun v hv =>
    (hs _).mpr ⟨(hw' _ hv).1.run.1.1,(hw' _ hv).1.run.1.2.1⟩
  have hcard := card_le_card hsub
  obtain ⟨F,hf,hf'⟩ := clean_supply h hc hlim hs ht hk hw hw'
  let J := insert (R.length+1) ((E ∩ S).image (pos R))
  have hj : J.card ≤ 400*q+2 := (card_insert_le _ _).trans (Nat.succ_le_succ
    (card_image_le.trans ((card_le_card inter_subset_left).trans hE)))
  have hex : ∀ y : F, ∃ j ∈ J, ∃ x ∈ Window P L y.val,
      ∃ z, Hook P C x z ∧ Slot R S z j := by
    intro y
    obtain ⟨hy,_,hl⟩ := hf' _ y.2
    obtain ⟨z,x,hx,hz⟩ := hy.hook h hl hG (by omega) hC hmax hs ht
    obtain ⟨j,hj,hh⟩ := slot_of h hr hmem hs hE' hy hx hz
    exact ⟨j,hj,x,hx,z,hz,hh⟩
  choose f hf1 hf2 using hex
  let g : F → J := fun y => ⟨_,hf1 y⟩
  have hi : Function.Injective g := by
    intro y v he
    obtain ⟨x,hx,z,ex,hz⟩ := hf2 y
    obtain ⟨u,hu,w,eu,hwv⟩ := hf2 v
    have hh : f y = f v := congrArg Subtype.val he
    rw [← hh] at hwv
    exact Subtype.ext (no_pair h hr hmem hs hE' (by omega) hlim (hf1 y)
      (hf' _ y.2) (hf' _ v.2) hx hu ex eu hz hwv)
  have : F.card ≤ J.card := by simpa using Fintype.card_le_of_injective _ hi
  omega

lemma square_step (hG : simple_graph_is_k_connected G k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hk : 10000*(q+1) ≤ k) : (q+2)*(k-q) ≤ C.length := by
  induction q with
  | zero =>
    exact iterate (by omega) hG hC hmax h.1
      (op3440_longest_cycle_length_le_longest_path_length_add_one G P h.2 C hC)
      hs ht (Nat.zero_le _) (by omega)
  | succ q ih =>
    have hl := ih (by omega)
    by_contra! hn
    have hc := short_cycle hG (by omega) (by omega : q+1 < k) hC hmax hn
    have hlen := detour_strict (by omega) hG hC hmax h hs ht
    obtain ⟨x,Q,hq',hx,hm⟩ := rich_end hG h hc hs ht (by omega) (by simpa using hl.trans hlen) (by omega)
    have hs' : ∀ v, v ∈ S ↔ v ∈ Q.reverse.support ∧ v ∈ C.support := by
      simp only [support_reverse,List.mem_reverse,hm,hs,implies_true]
    have hlen' := detour_strict (by omega) hG hC hmax hq'.rev hs' ht
    obtain ⟨z,R,hr,hz,hm'⟩ := rich_end hG hq'.rev hc hs' ht (by omega)
      (by simpa using hl.trans hlen') (by omega)
    exact square_obstruction hG hk hC hmax hr hc (fun v => (hs' v).trans
      (and_congr_left fun _ => (hm' v).symm)) ht (by simpa using hl) (by omega) hz hx
end OP3440.Fans

theorem op3440_mixed_intersection_quadratic_order {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (q : ℕ) (hq : 10000*(q+1) ≤ k)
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
  have hf := OP3440.Fans.square_step (P := P) hG hC hCmax ⟨hP,hPmax⟩ hS ht hq
  have hp := OP3440.Fans.detour_strict (P := P) (by omega) hG hC hCmax ⟨hP,hPmax⟩ hS ht
  have h0 := OP3440.Fans.union_count hP hC hS
  omega
