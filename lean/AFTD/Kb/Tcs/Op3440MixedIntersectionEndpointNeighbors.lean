import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionQuadraticOrder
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
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# op3440_mixed_intersection_endpoint_neighbors

Topic: graphs   Node: 7c296f0b7700

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1. A size-independent variant of the rotation and gap argument in op3440_mixed_intersection_quadratic_order.

Let q ≥ 0 and k ≥ 3000q+10 be integers. Let P be a longest simple path (over all choices of endpoints) and C a longest simple cycle (over all choices of basepoint) in a finite simple k-connected graph G. Suppose that for every simple path Q with exactly the same set of vertices as P and with initial vertex x outside C, the number of neighbors of x on C, plus 100q, is at least k. Then P and C have at least k common vertices.
-/

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {W E : Finset V}

lemma loose_limit {n : ℕ} (hc : Short C n) (hr : Long R) (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (hs : ∀ v ∈ S, v ∈ R.support) :
    ∃ L ≤ n, Limit C S q L ∧ ∃ B : Finset V, B.card ≤ 200*q ∧ Spaced R S B L := by
  classical
  let D := (range (n+1)).filter (fun n => ∃ (x y : V) (l : G.Walk x y),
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


end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {W E : Finset V}

lemma clean_large {n : ℕ} (h : Detour P) (hc : Short C n) (hm : Limit C S q L)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hk : 3000*q+10 ≤ k)
    (hw : k ≤ W.card + 1300*q + 3)
    (hb : ∀ y ∈ W, Bright P C S q L y ∧ 1 ≤ L) :
    ∃ F : Finset V, 400*q+2 < F.card ∧ F ⊆ W ∧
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
  refine ⟨W \ U,?_,sdiff_subset,?_⟩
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


end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {W E : Finset V}

lemma reconnect_keep (h : Detour P)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hu : u ∈ P.support) (hv : v ∈ P.support)
    (h1 : pos P x < pos P y) (h2 : pos P y < pos P u) (h3 : pos P u < pos P v)
    (ea : G.Adj a v) (eb : G.Adj b y) :
    ∃ L : G.Walk x u, L.IsPath ∧ L.support ⊆ P.support ∧ y ∈ L.support ∧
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
  refine ⟨_,join h6 h5 ?_,?_,?_,?_⟩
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
  · exact support_subset_support_append_right _ _ (List.mem_cons.mpr (.inr m.start_mem_support))
  · rw [pos_first] at ll
    rw [pos_last h.1] at lr
    simp only [length_append,length_reverse,length_cons]
    omega
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {E : Finset V}

lemma avoid_slot_keep (h : Detour P) (hr : Long R) (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hE : ∀ y ∈ S, y ∉ E → Regular R S L y)
    (hj : j ∈ insert (R.length+1) ((E ∩ S).image (pos R)))
    {M : G.Walk x u} (hm : M.IsPath) (hm' : M.support ⊆ P.support)
    (hcost : P.length ≤ M.length + L) (hkeep : ∃ y ∈ S, y ∉ E ∧ y ∈ M.support)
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
  obtain ⟨v,hv,hn,hvm⟩ := hkeep
  have hreg := hE _ hv hn
  have hvr := (he _).mpr ((hs _).mp hv).2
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
  have hne : pos R v ≠ pos R w := fun h => hn
    ((idx hvr ((he _).mpr ((hs _).mp h3).2) h).symm ▸ (mem_inter.mp hw).1)
  have := hreg.2 _ h3 (by omega)
  omega

lemma merge_keep (h : Detour P) (hy : Ready P C L y) (hv : Ready P C L v)
    (hx : x ∈ Window P L y) (hu : u ∈ Window P L v)
    (hle : pos P y < pos P v) (hy' : y ∈ S ∧ y ∉ E) (hv' : Lead P L v ∈ S ∧ Lead P L v ∉ E) :
    ∃ M : G.Walk x u, M.IsPath ∧ M.support ⊆ P.support ∧ P.length ≤ M.length+L ∧
      ∃ t ∈ S, t ∉ E ∧ t ∈ M.support := by
  obtain ⟨hxp,hlx,hrx⟩ := hx
  obtain ⟨hup,hlu,hru⟩ := hu
  have h2 : pos P y < pos P u := by
    by_contra! hn
    exact hv.full.2.2.2 y ⟨hy.full.1,hle,by omega⟩ hy.full.2.1
  by_cases h3 : pos P y + pos P v ≤ pos P x + pos P u + L + 1
  · obtain ⟨M,hm,hm',hk,he⟩ := reconnect_keep h hxp hy.full.1 hup hv.full.1 hlx h2 hlu hv.ar hy.br
    exact ⟨_,hm,hm',by omega,y,hy'.1,hy'.2,hk⟩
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
  obtain ⟨M,hm,hm',hk,he⟩ := reconnect_keep h.rev (show u ∈ P.reverse.support by simpa using hup)
    (show Lead P L v ∈ P.reverse.support by simpa using hvm)
    (show x ∈ P.reverse.support by simpa using hxp)
    (show Lead P L y ∈ P.reverse.support by simpa using hym)
    (by omega) (by omega) (by omega) hy.bl hv.al
  rw [length_reverse] at he
  exact ⟨_,hm.reverse,fun _ h => by simpa using hm' (by simpa using h),by rw [length_reverse]; omega,
    _,hv'.1,hv'.2,by simpa using hk⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {W E : Finset V}

lemma no_pair_keep (h : Detour P) (hr : Long R) (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (hE : ∀ y ∈ S, y ∉ E → Regular R S L y)
    (hK : ∀ t ∈ W, (t ∈ S ∧ t ∉ E) ∧ Lead P L t ∈ S ∧ Lead P L t ∉ E)
    (hy' : y ∈ W) (hv' : v ∈ W) (hm : Limit C S q L)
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
  · obtain ⟨M,hp,hp',hc,hm'⟩ := merge_keep h hy.1 hv.1 hx hu h1 (hK _ hy').1 (hK _ hv').2
    exact avoid_slot_keep h hr he hs hE hj hp hp' hc hm' hd hl hs'
  obtain ⟨M,hp,hp',hc,hm'⟩ := merge_keep h hv.1 hy.1 hu hx h1 (hK _ hv').1 (hK _ hy').2
  exact avoid_slot_keep h hr he hs hE hj hp hp' hc hm' hd.rev (by simpa using hl)
    (fun _ h => hs' _ (by simpa using h))
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {W E : Finset V}

lemma between_sites (hy : y ∈ P.support ∧ y ∈ C.support)
    (hv : v ∈ P.support) (hvc : v ∈ C.support) (h1 : pos P v < pos P y) :
    ∃ m, Run P C m y := by
  classical
  let D := P.support.toFinset.filter (fun v => v ∈ C.support ∧ pos P v < pos P y)
  have hvD : v ∈ D := mem_filter.mpr ⟨List.mem_toFinset.mpr hv,hvc,by omega⟩
  obtain ⟨u,hu,hm⟩ := exists_max_image D (pos P) ⟨_,hvD⟩
  obtain ⟨hu,huc,huy⟩ := mem_filter.mp hu
  have hup := List.mem_toFinset.mp hu
  let m := pos P y - (pos P u+1)
  have he : pos P u + m + 1 = pos P y := by unfold m; omega
  refine ⟨m,⟨hy.1,hy.2,by omega,?_⟩,?_⟩
  · rintro z ⟨hz,hz1,hz2⟩ hz'
    have := hm z (mem_filter.mpr ⟨List.mem_toFinset.mpr hz,hz',hz1⟩)
    omega
  unfold Lead
  rw [show pos P y-(m+1) = pos P u by omega,show P.getVert (pos P u) = u from P.getVert_support_idxOf hup]
  exact huc


end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {W E : Finset V}

def Exposed (P : G.Walk a b) (C : G.Walk c c) (S : Finset V) (q : ℕ) :=
  ∀ x ∈ P.support, x ∉ C.support → Access P x 0 → Rich G S q x

lemma tip_rich (h : Detour P) (hd : Exposed P C S q) {m : ℕ}
    (hy : Run P C m y) (hm : 1 ≤ m) (ha : G.Adj a y) : Rich G S q (Back P y) := by
  have hl := hy.1.2.2.1
  have he := edge_of_site h.1 hy.1.1 (by omega)
  have hb : Back P y ∈ P.support := P.getVert_mem_support _
  have he' := Access.turn h ha hb (i := 0) (by omega) (by omega)
  exact hd _ hb (hy.1.2.2.2 _ ⟨hb,by omega,by omega⟩) he'

lemma light_run (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hd : Exposed P C S q) (hlim : Limit C S q L) (hl : 1 ≤ L)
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
  have h2 := tip_rich h hd hy (by omega) har
  have hd' : Exposed P.reverse C S q := by
    intro x hx hx' hx''
    obtain ⟨z,w,Q,hq,hv,hi⟩ := hx''
    exact hd _ (by simpa using hx) hx' ⟨_,_,Q,hq,fun t => by simpa using hv t,hi⟩
  have h5 := tip_rich h.rev hd' (hy.rev h.1).1 (by omega) hbl
  have hR := edge_of_site h.1 hy.1.1 (by omega)
  have hL := back_left h.1 hy
  have hl' : Back P.reverse (Lead P m y) ∈ Window P m y :=
    ⟨by rw [← List.mem_reverse,← support_reverse]; exact P.reverse.getVert_mem_support _,by omega,by omega⟩
  have hr' : Back P y ∈ Window P m y := ⟨P.getVert_mem_support _,by omega,by omega⟩
  obtain ⟨l,hp,ho,ht⟩ := window_path h.1 hl' hr'
  have := hlim _ hp (fun _ h => hy.1.2.2.2 _ (ho _ h)) h5 h2
  unfold Rect.dist at ht
  have he : m = L := by omega
  subst L
  exact ⟨rfl,hy,har,hbr,hal,hbl,h2,h5⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {W E : Finset V}

lemma many_regular (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (hk : 3000*q+10 ≤ k) (hsize : k ≤ S.card+100*q)
    (hlim : Limit C S q L) (hl : 1 ≤ L) (hd : Exposed P C S q)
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
    obtain ⟨heq,hb'⟩ := light_run h hr hsr hd hlim hl (hm t) hys (hE' _ hys hye)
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

lemma low_obstruction (hG : simple_graph_is_k_connected G k) (hk : 3000*q+10 ≤ k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (ha : Rich G S q a) (hb : Rich G S q b) (ho : a ∉ C.support)
    (hsize : k ≤ S.card+100*q) (hd : Exposed P C S q) : False := by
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
  obtain ⟨W,hw,hw',hK⟩ := many_regular h hr hs hmem hk hsize hlim hl hd ha hb hE hE'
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
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {W E : Finset V}

lemma endpoint_case (hG : simple_graph_is_k_connected G k) (hk : 3000*q+10 ≤ k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (hd : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath →
      (∀ z, z ∈ Q.support ↔ z ∈ P.support) → x ∉ C.support →
      k ≤ {z : V | G.Adj x z ∧ z ∈ C.support}.ncard + 100*q) : False := by
  classical
  obtain ⟨x,Q,hq,_,hx,hm⟩ := detour_out hG h hs ht
  have hs' : ∀ v, v ∈ S ↔ v ∈ Q.reverse.support ∧ v ∈ C.support := by simp only [support_reverse,List.mem_reverse,hm,hs,implies_true]
  obtain ⟨z,R,hr,_,hz,hm'⟩ := detour_out hG hq.rev hs' ht
  have hmem : ∀ v, v ∈ R.support ↔ v ∈ P.support := by simp only [hm',support_reverse,List.mem_reverse,hm,implies_true]
  have hsr : ∀ v, v ∈ S ↔ v ∈ R.support ∧ v ∈ C.support := by simp only [hs,hmem,implies_true]
  have hall : ∀ u ∈ R.support, u ∉ C.support → Access R u 0 →
      k ≤ S.card + 100*q ∧ Rich G S q u := by
    intro u hu ho hac
    have hc := hac.closed hu
    obtain ⟨i,j,T,hT,hv,hi⟩ := hac
    have heq : i = u := idx T.start_mem_support ((hv _).mpr hu) (by rw [pos_first]; omega)
    subst i
    have ht' := hd _ _ _ hT.1 (fun v => (hv v).trans (hmem v)) ho
    rw [Set.ncard_eq_toFinset_card'] at ht'
    let B := {w : V | G.Adj u w ∧ w ∈ C.support}.toFinset
    have hB : ∀ w, w ∈ B ↔ G.Adj u w ∧ w ∈ C.support := by simp [B]
    have hb : B ⊆ S := fun v hv =>
      (hsr v).mpr ⟨hc _ ((hB v).mp hv).1,((hB v).mp hv).2⟩
    change k ≤ B.card + 100*q at ht'
    have := card_le_card hb
    refine ⟨by omega, S \ B,by rw [card_sdiff_of_subset hb]; omega,?_⟩
    intro v hv h'
    exact ((hB v).mp (Classical.byContradiction (fun hh => h' (mem_sdiff.mpr ⟨hv,hh⟩)))).1
  obtain ⟨hsize,ha⟩ := hall z R.start_mem_support hz ⟨_,_,R,hr,fun _ => Iff.rfl,by rw [pos_first]⟩
  have hb := (hall x R.end_mem_support hx ⟨_,_,R.reverse,hr.rev,fun _ => by simp,by rw [pos_first]⟩).2
  exact low_obstruction hG hk hC hmax hr hsr ht ha hb hz hsize (fun _ h ho ha => (hall _ h ho ha).2)
end OP3440.Fans

theorem op3440_mixed_intersection_endpoint_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (q : ℕ) (hq : 3000*q+10 ≤ k)
    (hd : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath →
      (∀ z, z ∈ Q.support ↔ z ∈ P.support) → x ∉ C.support →
      k ≤ {z : V | G.Adj x z ∧ z ∈ C.support}.ncard + 100*q) :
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
  exact OP3440.Fans.endpoint_case (P := P) hG hq hC hCmax ⟨hP,hPmax⟩ hS ht hd
