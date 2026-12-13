import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionEndpointNeighbors
import AFTD.Kb.Tcs.Op3440MixedIntersectionQuadraticOrder
import AFTD.Kb.Tcs.Op3440MixedIntersectionSuperlinearOrder
import AFTD.Kb.Tcs.Op3440MixedIntersectionNineOrder
import AFTD.Kb.Tcs.Op3440MixedIntersectionOrder
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440OffPathCycleScale
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G

/-!
# op3440_mixed_intersection_exterior_cycles

Topic: graphs   Node: 62f7eec106ce

Provenance: original. Related work: Original partial result for OP-3440, arXiv:2612.14683, Conjecture 1. Uses the exterior path and gap argument in op3440_mixed_intersection_endpoint_neighbors and the degree estimate in op3440_off_path_cycle_scale.

Let G be a finite simple k-connected graph, P a longest simple path over all choices of endpoints, and C a longest simple cycle over all choices of basepoint. Let d be a nonnegative integer and assume k ≥ 480d + 3010. If every simple cycle of G whose vertices all belong to V(P) ∖ V(C) has at most d edges, then P and C share at least k vertices.
-/

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect Linear
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

omit [Fintype V] in
lemma step_edge (_h : P.IsPath) (hx : x ∈ P.support) (hy : y ∈ P.support)
    (he : pos P x + 1 = pos P y) : G.Adj x y := by
  have := pos_lt _ hy
  have ha := P.adj_getVert_succ (i := pos P x) (by omega)
  rw [he,show pos P x = P.support.idxOf x from rfl,show pos P y = P.support.idxOf y from rfl,P.getVert_support_idxOf hx,P.getVert_support_idxOf hy] at ha
  exact ha

def TurnSites [DecidableRel G.Adj] (P : G.Walk a b) (C : G.Walk c c) (S : Finset V) : Finset V := by
  classical
  exact S.filter fun u => ∃ y ∈ P.support, y ∉ C.support ∧
    G.Adj a y ∧ pos P u + 1 = pos P y

lemma turn_sep [DecidableRel G.Adj] (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support) (ha : a ∉ C.support)
    (hu : u ∈ TurnSites P C S) (hv : v ∈ TurnSites P C S)
    (hlt : pos R u < pos R v) : pos R u + 4 ≤ pos R v := by
  classical
  obtain ⟨hu,y,hy,hyo,hay,hey⟩ := mem_filter.mp hu
  obtain ⟨hv,z,hz,hzo,haz,hez⟩ := mem_filter.mp hv
  obtain ⟨hup,huc⟩ := (hs _).mp hu
  obtain ⟨hvp,hvc⟩ := (hs _).mp hv
  have hyz : y ≠ z := by
    intro e
    subst z
    exact hlt.ne (congrArg _ (idx hup hvp (by omega)))
  have hp : (cons hay.symm haz.toWalk).IsPath :=
    (cons_isPath_iff ..).mpr ⟨haz.isPath_toWalk,by simp [hay.ne.symm,hyz]⟩
  have hh := stretch hr ((he _).mpr huc) ((he _).mpr hvc) hlt hp (by
    intro r hr hrc
    have hh := (he r).mp hrc
    simp only [support_cons,Adj.toWalk,support_nil,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact hyo hh
    · exact ha hh
    · exact hzo hh)
    (step_edge h.1 hup hy hey) (step_edge h.1 hvp hz hez).symm
  simpa [Adj.toWalk] using hh

lemma turn_charge [DecidableRel G.Adj] (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support) (ha : a ∉ C.support)
    (hu : u ∈ TurnSites P C S) (hv : v ∈ R.support)
    (hnear : pos R u + 1 = pos R v ∨ pos R v + 1 = pos R u) :
    v ∈ S ∧ ¬ G.Adj a v := by
  classical
  obtain ⟨hu,y,hy,hyo,hay,hey⟩ := mem_filter.mp hu
  obtain ⟨hup,huc⟩ := (hs _).mp hu
  have hur := (he _).mpr huc
  have e : G.Adj u v := hnear.elim (step_edge hr.1 hur hv)
    (fun e => (step_edge hr.1 hv hur e).symm)
  have hac : Access P u 0 := Access.turn h hay hup (by omega) (by omega)
  refine ⟨(hs _).mpr ⟨hac.closed hup _ e,(he _).mp hv⟩,?_⟩
  intro hav
  have ha' : a ∉ R.support := fun e => ha ((he _).mp e)
  have hy' : y ∉ R.support := fun e => hyo ((he _).mp e)
  have huy := step_edge h.1 hup hy hey
  rcases hnear with e|e
  · have hh := stretch hr hur hv (by omega) hay.symm.isPath_toWalk
      (by simp [ha',hy']) huy hav
    omega
  · have hh := stretch hr hv hur (by omega) hay.isPath_toWalk
      (by simp [ha',hy']) hav.symm huy.symm
    omega

lemma turn_size [DecidableRel G.Adj] (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support) (ha : a ∉ C.support) :
    2*(TurnSites P C S).card ≤ (S.filter (fun v => ¬ G.Adj a v)).card + 2 := by
  classical
  let U := TurnSites P C S
  let A := S.filter (fun v => ¬ G.Adj a v)
  let D := insert 0 (insert (R.length+2) (A.image (fun v => pos R v+1)))
  have hd : D.card ≤ A.card + 2 := (card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ card_image_le)))
  have hR : ∀ u ∈ U, u ∈ R.support :=
    fun u hu => (he _).mpr ((hs _).mp (mem_filter.mp hu).1).2
  have hD (u : V) (hu : u ∈ U) (j : ℕ) (hj : j = pos R u ∨ j = pos R u + 2) : j ∈ D := by
    by_cases h0 : j = 0
    · exact h0.symm ▸ mem_insert_self ..
    by_cases h1 : j = R.length+2
    · exact h1.symm ▸ mem_insert_of_mem (mem_insert_self ..)
    have := pos_lt _ (hR u hu)
    have hp : pos R (R.getVert (j-1)) + 1 = j := by rw [pos_get hr.1]; omega
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨_,mem_filter.mpr
      (turn_charge h hr hs he ha hu (R.getVert_mem_support (j-1)) (by omega)),hp⟩))
  have hi : Set.InjOn (pos R) U := fun _ ha _ hb => idx (hR _ ha) (hR _ hb)
  have hi' : Set.InjOn (fun v => pos R v+2) U :=
    fun _ ha _ hb he => hi ha hb (Nat.add_right_cancel he)
  have dis : Disjoint (U.image (pos R)) (U.image (fun v => pos R v+2)) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    obtain ⟨u,hu,hpos⟩ := mem_image.mp hj'
    have := turn_sep h hr hs he ha hu hv (by omega)
    omega
  have hsub : U.image (pos R) ∪ U.image (fun v => pos R v+2) ⊆ D := by
    intro j hj
    rcases mem_union.mp hj with hj|hj
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      exact hD u hu _ (.inl rfl)
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      exact hD u hu _ (.inr rfl)
  have h0 := (card_le_card hsub).trans hd
  rw [card_union_of_disjoint dis,card_image_of_injOn hi,card_image_of_injOn hi',← two_mul] at h0
  exact h0
end OP3440.Fans
namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect Linear
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}
def ZoneGroup (P : G.Walk a b) (T : Set V) (F : Finset V) : Prop :=
  ∀ x ∈ F, x ∈ T ∧ ∃ Q : G.Walk x b, Detour Q ∧
    (∀ v, v ∈ Q.support ↔ v ∈ P.support) ∧
    ∀ u v, s(u,v) ∈ Q.edges → s(u,v) ∈ P.edges ∨ u ∈ Pool P F ∧ v ∈ Pool P F

lemma zone_closed (h : Detour P) (ha : a ∈ T) :
    ∃ F : Finset V, F.Nonempty ∧ ZoneGroup P T F ∧
    ∀ x ∈ F, ∃ Q : G.Walk x b, Detour Q ∧ (∀ v, v ∈ Q.support ↔ v ∈ P.support) ∧
    ∀ y, G.Adj x y → y ∉ Pool P F →
      ∃ u ∈ Q.support, u ∉ T ∧ G.Adj u y ∧ pos Q u+1=pos Q y ∧ y = Back Q.reverse u := by
  classical
  let D := (univ : Finset (Finset V)).filter (fun F => a ∈ F ∧ ZoneGroup P T F)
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
  intro y hy hn
  obtain ⟨u,R,hr,_,hm,hpos,he',hr'⟩ := swing hq hy
  have hu : u ∈ Q.support := (hm _).mp R.start_mem_support
  have hback : y = Back Q.reverse u := by
    have h1 := reflected hq.1 hu
    have h2 := pos_lt _ (hq.closed _ hy)
    unfold Back
    rw [getVert_reverse,show Q.length - (pos Q.reverse u - 1) = pos Q y by omega]
    exact (Q.getVert_support_idxOf (hq.closed _ hy)).symm
  by_cases hu' : u ∈ T
  swap
  · exact ⟨_,hu,hu',step_edge hq.1 hu (hq.closed _ hy) hpos,hpos,hback⟩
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
open SimpleGraph SimpleGraph.Walk Finset Rect Linear
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

def ThinOn (G : SimpleGraph V) (T : Set V) (s : ℕ) : Prop :=
  ∀ n, Circuit G T n → n < s+2

def Region (P : G.Walk a b) (C : G.Walk c c) (B : Finset V) (x : V) : Set V :=
  {y | ∃ l : G.Walk x y, ∀ v ∈ l.support, v ∈ P.support ∧ v ∉ C.support ∧ v ∉ B}

variable {B : Finset V}

omit [Fintype V] [DecidableEq V] in
lemma region_end (h : y ∈ Region P C B x) :
    y ∈ P.support ∧ y ∉ C.support ∧ y ∉ B := by
  obtain ⟨l,h⟩ := h
  exact h _ l.end_mem_support

omit [Fintype V] [DecidableEq V] in
lemma region_next (h : y ∈ Region P C B x) (e : G.Adj y z)
    (hz : z ∈ P.support) (ho : z ∉ C.support) (hb : z ∉ B) : z ∈ Region P C B x := by
  obtain ⟨p,h⟩ := h
  refine ⟨p.append e.toWalk,?_⟩
  intro v hv
  rw [mem_support_append_iff] at hv
  rcases hv with hv|hv
  · exact h _ hv
  simp only [Adj.toWalk,support_cons,support_nil,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl
  · exact h _ p.end_mem_support
  exact ⟨hz,ho,hb⟩

lemma pool_light [DecidableRel G.Adj] [DecidablePred (· ∈ T)] {m : ℕ} {F : Finset V}
    (hf : F.Nonempty) (h : ∀ x ∈ F, x ∈ T) (ht : ThinOn G T m) (P : G.Walk a b) :
    ∃ x ∈ F, degreeOn G ((Pool P F).filter fun y => y ∈ T) x ≤ 6*m := by
  classical
  let W := (Pool P F).filter (fun y => y ∈ T)
  have hw : W.card ≤ 3*F.card := by
    have h0 := card_filter_le (Pool P F) (fun y => y ∈ T)
    have h1 : (F.image (Back P)).card ≤ F.card := card_image_le
    have h2 : (F.image (Back P.reverse)).card ≤ F.card := card_image_le
    have h3 := card_union_le F (F.image (Back P))
    have h4 := card_union_le (F ∪ F.image (Back P)) (F.image (Back P.reverse))
    unfold W
    unfold Pool at h0 ⊢
    omega
  have hf' : F ⊆ W := fun v hv => mem_filter.mpr
    ⟨mem_union_left _ (mem_union_left _ hv),h _ hv⟩
  have hdeg := degree_bound (G := G) (T := T) (d := m) W
    (fun _ h => (mem_filter.mp h).2) ht
  change ∃ x ∈ F, degreeOn G W x ≤ 6*m
  by_contra! hn
  have h1 : ∑ _x ∈ F, 6*m < ∑ x ∈ F, degreeOn G W x :=
    sum_lt_sum_of_nonempty hf hn
  have h2 := sum_le_sum_of_subset (f := degreeOn G W) hf'
  rw [sum_const,nsmul_eq_mul] at h1
  nlinarith only [h1,h2,hdeg,Nat.mul_le_mul_left (2*m) hw]

lemma rotate_rich {m : ℕ} (hG : simple_graph_is_k_connected G k)
    (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (ha : a ∉ C.support) (ha' : a ∉ B) (hb : B.card ≤ m+1)
    (ht : S.card < k) (hc : ThinOn G {v | v ∈ P.support ∧ v ∉ C.support} m)
    (hqm : 16*m+6 ≤ 100*q) :
    ∃ (x : V) (Q : G.Walk x b), Detour Q ∧ (∀ v, v ∈ Q.support ↔ v ∈ P.support) ∧
      x ∈ Region P C B a ∧ Rich G S q x ∧ k ≤ S.card+100*q := by
  classical
  have h0 : a ∈ Region P C B a :=
    ⟨.nil,by simpa using And.intro P.start_mem_support (And.intro ha ha')⟩
  obtain ⟨F,hF,hf,hh⟩ := zone_closed h h0
  let T := {v | v ∈ P.support ∧ v ∉ C.support}
  let W := (Pool P F).filter (fun v => v ∈ T)
  have hT : ∀ x ∈ F, x ∈ T := by
    intro x hx
    obtain ⟨hv,ho,_⟩ := region_end (hf _ hx).1
    exact ⟨hv,ho⟩
  obtain ⟨x,hx,hw⟩ := pool_light hF hT hc P
  obtain ⟨Q,hQ,heq,hn⟩ := hh _ hx
  have hxa := (hf _ hx).1
  have hxo := (region_end hxa).2.1
  have hsq : ∀ v, v ∈ S ↔ v ∈ Q.support ∧ v ∈ C.support := by
    simp only [hs,heq,implies_true]
  let A := S.filter fun v => ¬ G.Adj x v
  let U := TurnSites Q C S
  have hu : 2*U.card ≤ A.card+2 := turn_size hQ hr hsq he hxo
  let Y := (W.filter (G.Adj x)) ∪ B ∪ ((B ∪ U).image (Back Q.reverse))
  have hy : Y.card ≤ 6*m + B.card + (B.card+U.card) := by
    have hw' : (W.filter (G.Adj x)).card ≤ 6*m := hw
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hw' (le_refl _)))
      (card_image_le.trans (card_union_le _ _)))
  have hsub : univ.filter (G.Adj x) ⊆ (S \ A) ∪ Y := by
    intro y hy
    have e := (mem_filter.mp hy).2
    have hyp := (heq _).mp (hQ.closed y e)
    by_cases ho : y ∈ C.support
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(hs _).mpr ⟨hyp,ho⟩,
        fun h => (mem_filter.mp h).2 e⟩)
    apply mem_union_right
    by_cases hpool : y ∈ Pool P F
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨hpool,hyp,ho⟩,e⟩))
    by_cases hyb : y ∈ B
    · exact mem_union_left _ (mem_union_right _ hyb)
    obtain ⟨u,hu,hu',e',hpos,hback⟩ := hn y e hpool
    refine mem_union_right _ (mem_image.mpr ⟨u,?_,hback.symm⟩)
    by_cases hub : u ∈ B
    · exact mem_union_left _ hub
    have huo : u ∈ C.support := by
      by_contra huc
      exact hu' (region_next (region_next hxa e hyp ho hyb) e'.symm ((heq u).mp hu) huc hub)
    exact mem_union_right _ (mem_filter.mpr ⟨(hsq _).mpr ⟨hu,huo⟩,y,hQ.closed _ e,ho,e,hpos⟩)
  have haS : A ⊆ S := filter_subset _ _
  have h1 := ((min_deg hG x).trans (card_le_card hsub)).trans (card_union_le _ _)
  rw [card_sdiff_of_subset haS] at h1
  have h2 := card_le_card haS
  exact ⟨x,Q,hQ,heq,hxa,⟨A,by omega,fun v hv h' =>
    Classical.byContradiction (fun h => h' (mem_filter.mpr ⟨hv,h⟩))⟩,by omega⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect Linear
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {m L : ℕ}

omit [Fintype V] in
lemma shield (l : G.Walk x y) (hl : l.IsPath) (ho : ∀ v ∈ l.support, v ∈ T)
    (hc : ThinOn G T m) :
    ∃ B : Finset V, B.card ≤ m+1 ∧ x ∉ B ∧
      ∀ ⦃z : V⦄ (p : G.Walk x z), p.IsPath → (∀ v ∈ p.support, v ∈ T ∧ v ∉ B) →
        ∀ v ∈ p.support, v ∈ l.support → v = x := by
  classical
  let B := (Icc 1 m).image l.getVert
  have hB : B.card ≤ m+1 := by
    have h0 : B.card ≤ (Icc 1 m).card := card_image_le
    rw [Nat.card_Icc] at h0
    omega
  refine ⟨B.erase x,(card_erase_le ..).trans hB,by simp,?_⟩
  intro z p hp ht v hv hv'
  by_contra hvx
  obtain ⟨u,⟨hu,hux⟩,f,g,hfg,hf⟩ :=
    prefix_hit (p := p) {w | w ∈ l.support ∧ w ≠ x} ⟨v,hv,hv',hvx⟩
  have hfs : f.support ⊆ p.support := by rw [hfg]; exact support_subset_support_append_left _ _
  have hfp := (show (f.append g).IsPath from hfg ▸ hp).of_append_left
  have hi : 0 < pos l u := Nat.pos_of_ne_zero fun e =>
    hux (idx hu l.start_mem_support (e.trans (pos_first _).symm))
  have hn : m < pos l u := by
    by_contra! h
    exact (ht _ (hfs f.end_mem_support)).2 (mem_erase.mpr ⟨hux,
      mem_image.mpr ⟨pos l u,mem_Icc.mpr ⟨hi,h⟩,l.getVert_support_idxOf hu⟩⟩)
  obtain ⟨r,hr,he,hs⟩ := slice hl l.start_mem_support hu (by rw [pos_first]; omega)
  rw [pos_first] at he
  obtain ⟨w,e,t,rfl⟩ := exists_eq_cons_of_ne hux.symm f
  have hh := (cons_isPath_iff ..).mp hfp
  have ht' : ∀ v ∈ t.support, v ∈ T := fun v h => (ht _ (hfs (List.mem_cons_of_mem _ h))).1
  have hj : (r.append t.reverse).IsPath := by
    apply join hr hh.1.reverse
    intro v hv hv'
    rw [support_reverse,List.mem_reverse] at hv'
    exact hf _ (List.mem_cons_of_mem _ hv') ⟨(hs _ hv).1,fun he => hh.2 (he ▸ hv')⟩
  have h1 := hc _ ⟨x,w,_,hj,e.symm,by
    intro v hv
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    exact hv.elim (fun h => ho _ (hs _ h).1) (ht' _),rfl⟩
  rw [length_append] at h1
  omega

def Inside (P : G.Walk a b) (C : G.Walk c c) : Set V :=
  {v | v ∈ P.support ∧ v ∉ C.support}

lemma rich_extension (hG : simple_graph_is_k_connected G k) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (ht : S.card < k) (hc : ThinOn G (Inside P C) m)
    (hqm : 16*m+6 ≤ 100*q)
    (l : G.Walk x y) (hl : l.IsPath) (ho : ∀ v ∈ l.support, v ∈ Inside P C)
    (hx : Access P x 0) :
    ∃ z, ∃ r : G.Walk z y, r.IsPath ∧ (∀ v ∈ r.support, v ∈ Inside P C) ∧
      Rich G S q z ∧ l.length ≤ r.length ∧ (r.length ≤ l.length → Rich G S q x) := by
  classical
  obtain ⟨u,b',Q,hQ,hv,hpos⟩ := hx
  obtain ⟨hxp,hxo⟩ := ho _ l.start_mem_support
  have hux : u = x := idx Q.start_mem_support ((hv _).mpr hxp) (by rw [pos_first]; omega)
  subst u
  obtain ⟨B,hB,hxb,hshield⟩ := shield l hl ho hc
  have hsq : ∀ v, v ∈ S ↔ v ∈ Q.support ∧ v ∈ C.support := by
    simp only [hs,hv,implies_true]
  have hc' : ThinOn G {v | v ∈ Q.support ∧ v ∉ C.support} m := by
    simpa only [Inside,hv] using hc
  obtain ⟨z,D,_,_,⟨p,hp⟩,hz,_⟩ := rotate_rich hG hQ hr hsq he hxo hxb hB ht hc' hqm
  let t := p.bypass
  have ht' : t.IsPath := p.bypass_isPath
  have hto : ∀ v ∈ t.support, v ∈ Inside P C ∧ v ∉ B := by
    intro v h
    obtain ⟨h1,h2,h3⟩ := hp _ (p.support_bypass_subset_support h)
    exact ⟨⟨(hv _).mp h1,h2⟩,h3⟩
  have hj := join ht'.reverse hl (fun _ h => hshield t ht' hto _ (by simpa using h))
  refine ⟨z,_,hj,?_,hz,by simp,?_⟩
  · intro v h
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at h
    exact h.elim (fun h => (hto _ h).1) (ho _)
  intro hlen
  rw [length_append,length_reverse] at hlen
  have hex : x = z := eq_of_length_eq_zero (p := t) (by omega)
  rwa [hex]

lemma both_rich (hG : simple_graph_is_k_connected G k) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (ht : S.card < k) (hc : ThinOn G (Inside P C) m)
    (hqm : 16*m+6 ≤ 100*q) (hm : Limit C S q L)
    (l : G.Walk x y) (hl : l.IsPath) (ho : ∀ v ∈ l.support, v ∈ Inside P C)
    (hx : Access P x 0) (hy : Access P y 0) (hL : L ≤ l.length+1) :
    l.length+1 = L ∧ Rich G S q x ∧ Rich G S q y := by
  obtain ⟨z,r,hp,hp',hz,h1,h2⟩ := rich_extension hG hr hs he ht hc hqm l hl ho hx
  obtain ⟨u,t,ht,ht',hu,h3,h4⟩ := rich_extension hG hr hs he ht hc hqm r.reverse hp.reverse
    (fun _ h => hp' _ (by simpa using h)) hy
  have h5 := hm t ht (fun _ h => (ht' _ h).2) hu hz
  rw [length_reverse] at h3 h4
  exact ⟨by omega,h2 (by omega),h4 (by omega)⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect Linear
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}
variable {L : ℕ}
def EndLimit (P : G.Walk a b) (C : G.Walk c c) (S : Finset V) (q L : ℕ) : Prop :=
  ∀ ⦃x y⦄ (l : G.Walk x y), l.IsPath → (∀ v ∈ l.support, v ∈ Inside P C) →
    Access P x 0 → Access P y 0 → L ≤ l.length+1 →
    l.length+1 = L ∧ Rich G S q x ∧ Rich G S q y

lemma tip_access (h : Detour P) {m : ℕ}
    (hy : Run P C m y) (hm : 1 ≤ m) (ha : G.Adj a y) : Access P (Back P y) 0 := by
  have hl := hy.1.2.2.1
  have he := edge_of_site h.1 hy.1.1 (by omega)
  have hb : Back P y ∈ P.support := P.getVert_mem_support _
  have he' := Access.turn h ha hb (i := 0) (by omega) (by omega)
  exact he'

lemma tight_run (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hd : EndLimit P C S q L) (hl : 1 ≤ L)
    {m : ℕ} (hy : Run P C m y) (hy' : y ∈ S) (hreg : Regular R S L y)
    (har : G.Adj a y) (hbr : G.Adj b y) (hal : G.Adj a (Lead P m y))
    (hbl : G.Adj b (Lead P m y)) : m = L ∧ Bright P C S q L y := by
  have hv := hy.1.before h.1
  have hp : Lead P m y ∈ P.support := P.getVert_mem_support _
  have hl1 := reflected h.1 hp
  have hl2 := reflected h.1 hy.1.1
  have ha : Access P y m := by
    obtain ⟨u,v,Q,hq,hv',hl⟩ := Access.turn h.rev hbl (i := m)
      (show y ∈ P.reverse.support by simpa using hy.1.1) (by omega) (by omega)
    exact ⟨_,_,Q,hq,fun v => (hv' _).trans (by rw [support_reverse,List.mem_reverse]),hl⟩
  have hlo := cap_chosen h.1 hr hs hy' hreg ha
  have hx := tip_access h hy (by omega) har
  have hx' : Access P (Back P.reverse (Lead P m y)) 0 := by
    obtain ⟨z,w,Q,hq,hv,hi⟩ := tip_access h.rev (hy.rev h.1).1 (by omega) hbl
    exact ⟨_,_,Q,hq,fun t => by simpa using hv t,hi⟩
  have hR := edge_of_site h.1 hy.1.1 (by omega)
  have hL := back_left h.1 hy
  have hl' : Back P.reverse (Lead P m y) ∈ Window P m y :=
    ⟨by rw [← List.mem_reverse,← support_reverse]; exact P.reverse.getVert_mem_support _,by omega,by omega⟩
  have hr' : Back P y ∈ Window P m y := ⟨P.getVert_mem_support _,by omega,by omega⟩
  obtain ⟨l,hp,ho,ht⟩ := window_path h.1 hl' hr'
  unfold Rect.dist at ht
  obtain ⟨hL',h5,h2⟩ := hd l hp (fun _ h => ⟨(ho _ h).1,hy.1.2.2.2 _ (ho _ h)⟩) hx' hx (by omega)
  have he : m = L := by omega
  rw [← he]
  exact ⟨rfl,hy,har,hbr,hal,hbl,h2,h5⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {W E : Finset V}

lemma many_tight (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (hk : 3000*q+10 ≤ k) (hsize : k ≤ S.card+100*q)
    (hl : 1 ≤ L) (hd : EndLimit P C S q L)
    (ha : Rich G S q a) (hb : Rich G S q b) (hE : E.card ≤ 400*q+1)
    (hE' : ∀ y ∈ S, y ∉ E → Regular R S L y) :
    ∃ W : Finset V, k ≤ W.card + 1300*q + 3 ∧
      (∀ y ∈ W, Bright P C S q L y ∧ 1 ≤ L) ∧
      (∀ y ∈ W, (y ∈ S ∧ y ∉ E) ∧ Lead P L y ∈ S ∧ Lead P L y ∉ E) := by
  classical
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hb
  let D := A ∪ B ∪ E
  have hD : D.card ≤ 600*q+1 := by
    have := card_union_le A B
    have := card_union_le (A ∪ B) E
    unfold D
    omega
  obtain ⟨z,hz,hmin⟩ := exists_min_image S (pos P) (card_pos.mp (by omega))
  let U := S \ insert z D
  have hu : S.card ≤ U.card + (600*q+2) := by
    have h0 : S.card ≤ U.card + (insert z D).card := card_le_card_sdiff_add_card
    have h1 := card_insert_le z D
    omega
  have hex : ∀ y : U, ∃ m, Run P C m y.val := by
    rintro ⟨y,hy⟩
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    have h1 := hmin y hy
    have h2 : pos P z ≠ pos P y := by
      intro h2
      exact hn (mem_insert.mpr (.inl (idx ((hs _).mp hz).1 ((hs _).mp hy).1 h2).symm))
    exact between_sites ((hs _).mp hy) ((hs _).mp hz).1 ((hs _).mp hz).2 (lt_of_le_of_ne h1 h2)
  choose m hm using hex
  let f := fun y : U => Lead P (m y) y.val
  let T : Finset U := univ.filter fun y => f y ∈ D
  have ht : T.card ≤ D.card := by
    have hi : Function.Injective f := fun y v h1 => Subtype.ext (run_inj h.1 (hm y) (hm v) h1)
    have hsub : T.image f ⊆ D := by
      intro v hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hy).2
    have := card_le_card hsub
    rwa [card_image_of_injective _ hi] at this
  let Z := T.image Subtype.val
  have hz' : Z.card ≤ T.card := card_image_le
  have hsr : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support := by simp only [he,hs,implies_true]
  have hall : ∀ y ∈ U \ Z, (Bright P C S q L y ∧ 1 ≤ L) ∧
      ((y ∈ S ∧ y ∉ E) ∧ Lead P L y ∈ S ∧ Lead P L y ∉ E) := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    let t : U := ⟨y,hy⟩
    have hf : f t ∉ D := fun hh =>
      hn (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩)
    have hys := (mem_sdiff.mp hy).1
    have hyd : y ∉ D := fun he => (mem_sdiff.mp hy).2 (mem_insert_of_mem he)
    have hfs : f t ∈ S := (hs _).mpr ⟨P.getVert_mem_support _,(hm t).2⟩
    have hye : y ∉ E := fun h => hyd (mem_union_right _ h)
    have hfe : f t ∉ E := fun h => hf (mem_union_right _ h)
    obtain ⟨heq,hb'⟩ := tight_run h hr hsr hd hl (hm t) hys (hE' _ hys hye)
      (ha y hys (fun h => hyd (mem_union_left _ (mem_union_left _ h))))
      (hb y hys (fun h => hyd (mem_union_left _ (mem_union_right _ h))))
      (ha _ hfs (fun h => hf (mem_union_left _ (mem_union_left _ h))))
      (hb _ hfs (fun h => hf (mem_union_left _ (mem_union_right _ h))))
    refine ⟨⟨hb',hl⟩,⟨hys,hye⟩,?_⟩
    rw [← heq]
    exact ⟨hfs,hfe⟩
  refine ⟨U \ Z,?_,fun _ h => (hall _ h).1,fun _ h => (hall _ h).2⟩
  have : U.card ≤ (U \ Z).card + Z.card := card_le_card_sdiff_add_card
  omega
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

lemma thin_obstruction (hG : simple_graph_is_k_connected G k) (hk : 3000*q+10 ≤ k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (ha : Rich G S q a) (hb : Rich G S q b) (ho : a ∉ C.support)
    (hsize : k ≤ S.card+100*q) {m : ℕ} (hthin : ThinOn G (Inside P C) m) (hqm : 16*m+6 ≤ 100*q) : False := by
  classical
  have he := length_dropLast_add_one hC.not_nil
  have hm := edge_max (adj_penultimate hC.not_nil) he (by
    have := op3440_k_connected_longest_cycle_length_gt G k (by omega) hG C hC hmax
    omega) hmax
  let R := C.dropLast
  have hr : Long R := ⟨hC.isPath_dropLast,hm⟩
  have hmem : ∀ v, v ∈ R.support ↔ v ∈ C.support := mem_dl hC
  have hsr : ∀ v ∈ S, v ∈ R.support := fun v hv => (hmem _).mpr ((hs _).mp hv).2
  have hc : Short C (Fintype.card V) := by
    intro _ _ l hp _
    have := card_le_univ l.support.toFinset
    rw [List.toFinset_card_of_nodup hp.support_nodup,length_support] at this
    omega
  obtain ⟨L,hL,hlim,B,hB,hsp⟩ := loose_limit (q := q) hc hr hmem hsr
  have hl : 1 ≤ L := by
    have := hlim (.nil : G.Walk a a) IsPath.nil (by simpa using ho) ha ha
    simpa using this
  obtain ⟨E,hE,hE'⟩ := irregular hr.1 hsr hB hsp
  have hd : EndLimit P C S q L := fun _ _ l hp ho => both_rich hG hr hs hmem ht hthin hqm hlim l hp ho
  obtain ⟨W,hw,hw',hK⟩ := many_tight h hr hs hmem hk hsize hl hd ha hb hE hE'
  obtain ⟨F,hf,hwf,hf'⟩ := clean_large h hc hlim hs ht hk hw hw'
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
    exact Subtype.ext (no_pair_keep h hr hmem hs hE' hK (hwf y.2) (hwf v.2) hlim (hf1 y)
      (hf' _ y.2) (hf' _ v.2) hx hu ex eu hz hwv)
  have : F.card ≤ J.card := by simpa using Fintype.card_le_of_injective _ hi
  omega


end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect Linear
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

lemma thin_end {m : ℕ} (hG : simple_graph_is_k_connected G k) (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (ht : S.card < k) (hc : ThinOn G (Inside P C) m)
    (hqm : 16*m+6 ≤ 100*q) :
    ∃ (x : V) (Q : G.Walk x b), Detour Q ∧ (∀ v, v ∈ Q.support ↔ v ∈ P.support) ∧
      x ∉ C.support ∧ Rich G S q x ∧ k ≤ S.card+100*q := by
  obtain ⟨u,L,hL,_,hu,hp⟩ := detour_out hG h hs ht
  have hs' : ∀ v, v ∈ S ↔ v ∈ L.support ∧ v ∈ C.support := by
    simp only [hs,hp,implies_true]
  have hc' : ThinOn G {v | v ∈ L.support ∧ v ∉ C.support} m := by simpa only [Inside,hp] using hc
  obtain ⟨x,Q,hQ,hq,hx,hh,h1⟩ := rotate_rich hG hL hr hs' he hu
    (notMem_empty _) (by simp) ht hc' hqm
  exact ⟨_,_,hQ,fun v => (hq v).trans (hp v),(region_end hx).2.1,hh,h1⟩

lemma thin_case {m : ℕ} (hG : simple_graph_is_k_connected G k) (hk : 3000*q+10 ≤ k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (ht : S.card < k) (hc : ThinOn G (Inside P C) m)
    (hqm : 16*m+6 ≤ 100*q) : False := by
  have he := length_dropLast_add_one hC.not_nil
  have hm := edge_max (adj_penultimate hC.not_nil) he (by
    have := op3440_k_connected_longest_cycle_length_gt G k (by omega) hG C hC hmax
    omega) hmax
  let R := C.dropLast
  have hr : Long R := ⟨hC.isPath_dropLast,hm⟩
  have hmem : ∀ v, v ∈ R.support ↔ v ∈ C.support := mem_dl hC
  obtain ⟨x,Q,hq,hv,_,hx,hsize⟩ := thin_end hG h hr hs hmem ht hc hqm
  have hs' : ∀ v, v ∈ S ↔ v ∈ Q.reverse.support ∧ v ∈ C.support := by
    simp only [hs,hv,support_reverse,List.mem_reverse,implies_true]
  have hc' : ThinOn G (Inside Q.reverse C) m := by
    simpa only [Inside,hv,support_reverse,List.mem_reverse] using hc
  obtain ⟨z,D,hD,hv',hz,hrz,_⟩ := thin_end hG hq.rev hr hs' hmem ht hc' hqm
  have hsD : ∀ v, v ∈ S ↔ v ∈ D.support ∧ v ∈ C.support := by
    simp only [hs',hv',implies_true]
  have hcD : ThinOn G (Inside D C) m := by simpa only [Inside,hv'] using hc'
  exact thin_obstruction hG hk hC hmax hD hsD ht hrz hx hz hsize hcD hqm

omit [Fintype V] [DecidableEq V] in
lemma thin_of_cycle_bound {m : ℕ}
    (h : ∀ (x : V) (D : G.Walk x x), D.IsCycle →
      (∀ v ∈ D.support, v ∈ T) → D.length ≤ m) : ThinOn G T (max 1 (m-1)) := by
  rintro n ⟨u,v,l,hl,e,ho,rfl⟩
  by_cases hg : 2 ≤ l.length
  · have hj : (cons e l).IsCycle :=
      (cons_isCycle_iff _ _).mpr ⟨hl,op3440_closing_edge_not_mem_edges _ hl hg⟩
    have hh := h _ _ hj (by
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ho _ l.end_mem_support
      exact ho _ hw)
    rw [length_cons] at hh
    omega
  omega
end OP3440.Fans

theorem op3440_mixed_intersection_exterior_cycles {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (d : ℕ) (hk : 480*d+3010 ≤ k)
    (hd : ∀ (x : V) (D : G.Walk x x), D.IsCycle →
      (∀ z ∈ D.support, z ∈ P.support ∧ z ∉ C.support) → D.length ≤ d) :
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
  have hthin : OP3440.Fans.ThinOn G (OP3440.Fans.Inside P C) (max 1 (d-1)) :=
    OP3440.Fans.thin_of_cycle_bound hd
  exact OP3440.Fans.thin_case (P := P) (q := (k-10)/3000) hG (by omega)
    hC hCmax ⟨hP,hPmax⟩ hS ht hthin (by omega)
