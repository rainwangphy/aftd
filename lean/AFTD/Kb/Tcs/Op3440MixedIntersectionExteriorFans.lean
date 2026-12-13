import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionExteriorCycles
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
# op3440_mixed_intersection_exterior_fans

Topic: graphs   Node: fed788123315

Provenance: original. Related work: Original partial result on OP-3440, arXiv:2612.14683, Conjecture 1. Builds on op3440_mixed_intersection_exterior_cycles and op3440_mixed_intersection_endpoint_neighbors.

Let G be a finite simple k-connected graph. Let P and C be respectively a longest simple path and a longest simple cycle in G, with fewer than k common vertices. Let q be a positive integer with k ≥ 3000q + 10. For every set J of at most q vertices, the subgraph induced on V(P) ∖ (V(C) ∪ J) contains a simple path p, a vertex x outside p, and more than 2q distinct vertices of p that are either all adjacent to x or all joined to x by two-edge paths with distinct internal vertices outside p in this subgraph. The center x can be chosen to be the initial vertex of a longest simple path Q of G with exactly the same vertex set as P.
-/

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect Linear
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {D B : Finset V} {X : Set V}

def Minus (T : Set V) (D : Finset V) : Set V := {v | v ∈ T ∧ v ∉ D}

def TrackSet (G : SimpleGraph V) (T : Set V) (B : Finset V) :=
  B = ∅ ∨ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
    (∀ z ∈ p.support, z ∈ T) ∧ ∀ z, z ∈ p.support ↔ z ∈ B

def Limited (G : SimpleGraph V) (T X : Set V) (q : ℕ) : Prop :=
  ∀ x ∈ T, x ∈ X → ∀ (B : Finset V), TrackSet G T B → x ∉ B →
  ∀ U : Finset V, U ⊆ B →
    ((∀ v ∈ U, G.Adj x v) ∨
      ∃ f : V → V, Set.InjOn f (U : Set V) ∧
        ∀ v ∈ U, f v ∈ T ∧ f v ∉ B ∧ G.Adj x (f v) ∧ G.Adj (f v) v) → U.card ≤ 2*q

omit [Fintype V] in
lemma track_tail {l : G.Walk x y} (hl : l.IsPath) (ho : ∀ v ∈ l.support, v ∈ T) :
    TrackSet G T (l.support.tail.toFinset) ∧ x ∉ l.support.tail.toFinset := by
  refine ⟨?_,fun h => no_tail hl (List.mem_toFinset.mp h)⟩
  cases l with
  | nil => exact .inl (by simp)
  | cons e p =>
    refine .inr ⟨_,_,p,((cons_isPath_iff ..).mp hl).1,
      fun v hv => ho _ (List.mem_cons_of_mem _ hv),?_⟩
    simp

def TouchGraph (G : SimpleGraph V) (X : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ X ∨ y ∈ X)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma low_point {M : SimpleGraph V} [DecidableRel M.Adj] (hm : M = TouchGraph G X)
    (hc : Limited G T X q) (hpos : 1 ≤ q)
    {W : Finset V} (hw : W.Nonempty) (ht : ∀ v ∈ W, v ∈ T) :
    ∃ x ∈ W, degreeOn M W x ≤ 4*q := by
  classical
  by_contra! hn
  have hed : ∀ x y, M.Adj x y → G.Adj x y ∧ (x ∈ X ∨ y ∈ X) := by
    subst M
    exact fun _ _ h => h
  let F := fun n => ∃ (a b : V) (p : G.Walk a b), a ∈ X ∧ p.IsPath ∧
    (∀ v ∈ p.support, v ∈ W) ∧ p.length = n
  obtain ⟨x,hx⟩ := hw
  have h0 : F 0 := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (W.filter (M.Adj x)).card from
      (Nat.zero_le _).trans_lt (hn x hx))
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    rcases (hed _ _ he).2 with h|h
    · exact ⟨x,x,.nil,h,IsPath.nil,by simp [hx],rfl⟩
    exact ⟨y,y,.nil,h,IsPath.nil,by simp [hy],rfl⟩
  obtain ⟨a,b,p,hx,hp,hW,he⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) h0
  have ha := hW a p.start_mem_support
  let B := p.support.tail.toFinset
  obtain ⟨hb,hnb⟩ := track_tail hp (T := T) (fun v hv => ht _ (hW _ hv))
  have lim := hc a (ht _ ha) hx B hb hnb
  let N := W.filter (M.Adj a)
  let I := N.filter fun v => v ∈ B
  have hi : I.card ≤ 2*q := lim I (fun _ h => (mem_filter.mp h).2)
    (.inl fun _ h => (hed _ _ (mem_filter.mp (mem_filter.mp h).1).2).1)
  let A := (univ : Finset (Finset V)).filter (fun U =>
    U ⊆ B ∧ ∃ f : V → V, Set.InjOn f (U : Set V) ∧ ∀ v ∈ U, f v ∈ N ∧ f v ∉ B ∧ G.Adj (f v) v)
  have hem : ∅ ∈ A := mem_filter.mpr ⟨mem_univ _, empty_subset _, id,
    fun _ _ _ _ h => h,by simp⟩
  obtain ⟨U,hu,hmax⟩ := exists_max_image A card ⟨_,hem⟩
  obtain ⟨hs,f,hf,hf'⟩ := (mem_filter.mp hu).2
  have hub : U.card ≤ 2*q := by
    refine lim _ hs (.inr ⟨f,hf,?_⟩)
    intro v hv
    obtain ⟨h,h1,h2⟩ := hf' _ hv
    exact ⟨ht _ (mem_filter.mp h).1,h1,(hed _ _ (mem_filter.mp h).2).1,h2⟩
  obtain ⟨y,hy⟩ : (N \ (I ∪ U.image f)).Nonempty := by
    apply sdiff_nonempty.mpr
    intro h
    have h1 := ((card_le_card h).trans (card_union_le _ _)).trans
      (Nat.add_le_add hi (card_image_le.trans hub))
    have h2 : 4*q < N.card := hn a ha
    omega
  obtain ⟨hyn,hyn'⟩ := mem_sdiff.mp hy
  obtain ⟨hy,ey⟩ := mem_filter.mp hyn
  have hyb : y ∉ B := fun h => hyn' (mem_union_left _ (mem_filter.mpr ⟨hyn,h⟩))
  have hya : y ∉ p.support := fun h =>
    ((mem_support_iff p).mp h).elim (fun h' => ey.ne h'.symm) (fun h => hyb (List.mem_toFinset.mpr h))
  have hye := (hed _ _ ey).1.symm
  have hq := (cons_isPath_iff hye p).mpr ⟨hp,hya⟩
  have hsub : ∀ v ∈ (cons hye p).support, v ∈ W := by
    intro v hv
    exact (List.mem_cons.mp hv).elim (fun h => h.symm ▸ hy) (hW _)
  have hyx : y ∉ X := by
    intro h
    have h1 := Nat.le_findGreatest (P := F) hq.length_lt.le ⟨_,_,_,h,hq,hsub,rfl⟩
    rw [length_cons] at h1
    omega
  obtain ⟨z,hz⟩ : ((W.filter (M.Adj y)) \ insert a U).Nonempty := by
    apply sdiff_nonempty.mpr
    intro h
    have h1 := (card_le_card h).trans (card_insert_le _ _)
    have h2 : 4*q < (W.filter (M.Adj y)).card := hn y hy
    omega
  obtain ⟨hz,hzn⟩ := mem_sdiff.mp hz
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  obtain ⟨ez',hzx⟩ := hed _ _ ez
  have hzp : z ∈ p.support := by
    by_contra hh
    have h1 := (cons_isPath_iff ez'.symm (cons hye p)).mpr
      ⟨hq,fun h => (List.mem_cons.mp h).elim ez.ne.symm hh⟩
    have h2 := Nat.le_findGreatest (P := F) h1.length_lt.le
      ⟨_,_,_,hzx.resolve_left hyx,h1,fun v hv =>
        (List.mem_cons.mp hv).elim (fun h => h.symm ▸ hz) (hsub _),rfl⟩
    rw [length_cons,length_cons] at h2
    omega
  have hzb : z ∈ B := List.mem_toFinset.mpr (((mem_support_iff p).mp hzp).resolve_left
    (fun h => hzn (mem_insert.mpr (.inl h))))
  have hzu : z ∉ U := fun h => hzn (mem_insert_of_mem h)
  let g := fun v => if v = z then y else f v
  have hgy : ∀ v ∈ U, g v = f v := fun v hv => if_neg (fun e : v = z => hzu (e ▸ hv))
  have hfne : ∀ v ∈ U, f v ≠ y := fun v hv e =>
    hyn' (mem_union_right _ (mem_image.mpr ⟨v,hv,e⟩))
  have hga : insert z U ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _,insert_subset hzb hs,g,?_,?_⟩
    · intro v hv w hw h
      rcases mem_insert.mp (show v ∈ insert z U from hv) with ev|hv'
      · subst v
        rcases mem_insert.mp (show w ∈ insert z U from hw) with ew|hw'
        · exact ew.symm
        rw [hgy w hw',show g z = y by simp [g]] at h
        exact (hfne w hw' h.symm).elim
      rcases mem_insert.mp (show w ∈ insert z U from hw) with ew|hw'
      · subst w
        rw [hgy v hv',show g z = y by simp [g]] at h
        exact (hfne v hv' h).elim
      exact hf hv' hw' ((hgy v hv').symm.trans (h.trans (hgy w hw')))
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · simpa [g] using And.intro hyn (And.intro hyb ez')
    rw [hgy v hv]
    exact hf' _ hv
  have h1 := hmax _ hga
  rw [card_insert_of_notMem hzu] at h1
  omega

lemma low_after {M : SimpleGraph V} [DecidableRel M.Adj] (hm : M = TouchGraph G X) (hq : 1 ≤ q) (hc : Limited G (Minus T D) X q)
    (hd : D.card ≤ q) {W : Finset V} (hw : W.Nonempty) (ht : ∀ v ∈ W, v ∈ T) :
    ∃ x ∈ W, degreeOn M W x ≤ 5*q := by
  by_cases hsub : W ⊆ D
  · obtain ⟨x,hx⟩ := hw
    exact ⟨x,hx,((card_filter_le ..).trans (card_le_card hsub)).trans (by omega)⟩
  obtain ⟨x,hx,h⟩ := low_point hm hc hq (sdiff_nonempty.mpr hsub)
    (fun v hv => ⟨ht _ (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩)
  refine ⟨_,(mem_sdiff.mp hx).1,?_⟩
  have hsub' : W.filter (M.Adj x) ⊆ ((W \ D).filter (M.Adj x)) ∪ D := by
    intro v hv
    obtain ⟨hv,e⟩ := mem_filter.mp hv
    by_cases hh : v ∈ D
    · exact mem_union_right _ hh
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,hh⟩,e⟩)
  exact ((card_le_card hsub').trans (card_union_le _ _)).trans
    ((Nat.add_le_add h hd).trans (by omega))

lemma low_sum {M : SimpleGraph V} [DecidableRel M.Adj] (hm : M = TouchGraph G X) (hq : 1 ≤ q) (hc : Limited G (Minus T D) X q)
    (hd : D.card ≤ q) (W : Finset V) (ht : ∀ v ∈ W, v ∈ T) :
    ∑ v ∈ W, degreeOn M W v ≤ 2*(5*q)*W.card := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with he|hw
    · simp [he]
    obtain ⟨x,hx,hl⟩ := low_after hm hq hc hd hw ht
    have hle := ih _ (erase_ssubset hx) (fun v hv => ht v (mem_of_mem_erase hv))
    rw [degree_erase W x hx]
    have he := card_erase_add_one hx
    calc
      _ ≤ 2*(5*q)*(W.erase x).card + 2*(5*q) := Nat.add_le_add hle (Nat.mul_le_mul_left _ hl)
      _ = _ := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,he]

lemma pool_low [DecidableRel G.Adj] [DecidablePred (· ∈ T)] {F : Finset V}
    (hf : F.Nonempty) (h : ∀ x ∈ F, x ∈ T) (hc : Limited G (Minus T D) X q) (hd : D.card ≤ q)
    (hq : 1 ≤ q) (hX : ∀ x ∈ F, x ∈ X) (P : G.Walk a b) :
    ∃ x ∈ F, degreeOn G ((Pool P F).filter fun y => y ∈ T) x ≤ 30*q := by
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
  let M := TouchGraph G X
  let : DecidableRel M.Adj := Classical.decRel _
  have hdeg := low_sum (M := M) rfl hq hc hd W (fun _ h => (mem_filter.mp h).2)
  have he : ∀ x ∈ F, degreeOn M W x = degreeOn G W x := by
    intro x hx
    unfold degreeOn
    congr 1
    ext v
    simp only [mem_filter, M, TouchGraph, hX x hx, true_or, and_true]
  change ∃ x ∈ F, degreeOn G W x ≤ 30*q
  by_contra! hn
  have h1 : ∑ _x ∈ F, 30*q < ∑ x ∈ F, degreeOn M W x :=
    sum_lt_sum_of_nonempty hf fun x h => (hn _ h).trans_eq (he x h).symm
  have h2 := sum_le_sum_of_subset (f := degreeOn M W) hf'
  rw [sum_const,nsmul_eq_mul] at h1
  nlinarith only [h1,h2,hdeg,Nat.mul_le_mul_left (2*(5*q)) hw]


def Available (P : G.Walk a b) : Set V :=
  {x | ∃ (y : V) (Q : G.Walk x y), Detour Q ∧ (∀ v, v ∈ Q.support ↔ v ∈ P.support)}

omit [Fintype V] [DecidableEq V] in
lemma available_eq (h : ∀ v, v ∈ P.support ↔ v ∈ R.support) : Available P = Available R := by
  ext x
  simp only [Available, Set.mem_ofPred_eq,h]

lemma rotate_limited {E : Finset V} (hG : simple_graph_is_k_connected G k)
    (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (ha : a ∉ C.support) (ha' : a ∉ B ∪ E)
    (hb : TrackSet G (Minus (Inside P C) D) B) (he' : E.card ≤ q)
    (hsep : B = ∅ ∨ D = E)
    (ht : S.card < k) (hc : Limited G (Minus (Inside P C) D) (Available P) q)
    (hd : D.card ≤ q) (hq : 1 ≤ q) :
    ∃ (x : V) (Q : G.Walk x b), Detour Q ∧ (∀ v, v ∈ Q.support ↔ v ∈ P.support) ∧
      x ∈ Region P C (B ∪ E) a ∧ Rich G S q x ∧ k ≤ S.card+98*q := by
  classical
  have h0 : a ∈ Region P C (B ∪ E) a :=
    ⟨.nil,by simpa using And.intro P.start_mem_support (And.intro ha ha')⟩
  obtain ⟨F,hF,hf,hh⟩ := zone_closed h h0
  let T := {v | v ∈ P.support ∧ v ∉ C.support}
  let W := (Pool P F).filter (fun v => v ∈ T)
  have hT : ∀ x ∈ F, x ∈ T := by
    intro x hx
    obtain ⟨hv,ho,_⟩ := region_end (hf _ hx).1
    exact ⟨hv,ho⟩
  have hX : ∀ x ∈ F, x ∈ Available P := by
    intro x hx
    obtain ⟨Q,hQ,he,_⟩ := hh _ hx
    exact ⟨_,Q,hQ,he⟩
  obtain ⟨x,hx,hw⟩ := pool_low hF hT hc hd hq hX P
  obtain ⟨Q,hQ,heq,hn⟩ := hh _ hx
  have hxa := (hf _ hx).1
  have hxo := (region_end hxa).2.1
  have hsq : ∀ v, v ∈ S ↔ v ∈ Q.support ∧ v ∈ C.support := by
    simp only [hs,heq,implies_true]
  let A := S.filter fun v => ¬ G.Adj x v
  let U := TurnSites Q C S
  have hu : 2*U.card ≤ A.card+2 := turn_size hQ hr hsq he hxo
  let N := B.filter (G.Adj x)
  let M := B.filter fun u => Back Q.reverse u ∈ Minus (Inside P C) D ∧
    Back Q.reverse u ∉ B ∧ G.Adj x (Back Q.reverse u) ∧ G.Adj (Back Q.reverse u) u ∧
    pos Q u+1 = pos Q (Back Q.reverse u) ∧ u ∈ Q.support
  have hNM : N.card ≤ 2*q ∧ M.card ≤ 2*q := by
    rcases hsep with hbe|hde
    · simp [N,M,hbe]
    obtain ⟨hxp,_,hxe⟩ := region_end hxa
    rw [← hde] at hxe
    have hx' : x ∈ Minus (Inside P C) D := ⟨⟨hxp,hxo⟩,fun h => hxe (mem_union_right _ h)⟩
    have hlim := hc _ hx' (hX _ hx) _ hb (fun h => hxe (mem_union_left _ h))
    refine ⟨hlim N (filter_subset ..) (.inl (fun _ h => (mem_filter.mp h).2)),
      hlim M (filter_subset ..) (.inr ⟨Back Q.reverse,?_,?_⟩)⟩
    · intro v hv w hw hew
      obtain ⟨_,_,_,_,_,h1,hv⟩ := mem_filter.mp (show v ∈ M from hv)
      obtain ⟨_,_,_,_,_,h2,hw⟩ := mem_filter.mp (show w ∈ M from hw)
      rw [hew] at h1
      exact idx hv hw (by omega)
    intro v hv
    obtain ⟨_,h1,h2,h3,h4,_⟩ := mem_filter.mp hv
    exact ⟨h1,h2,h3,h4⟩
  let Y := ((W.filter (G.Adj x)) ∪ (N ∪ E)) ∪ (((E ∪ M) ∪ U).image (Back Q.reverse))
  have hy : Y.card ≤ 48*q + U.card := by
    have hw' : (W.filter (G.Adj x)).card ≤ 30*q := hw
    refine (card_union_le _ _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hw' (card_union_le _ _)))
      (card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add
         (card_union_le _ _) (le_refl _))))).trans ?_)
    omega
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
    by_cases hyb : y ∈ B ∪ E
    · apply mem_union_left
      apply mem_union_right
      rcases mem_union.mp hyb with hb|he
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,e⟩)
      exact mem_union_right _ he
    obtain ⟨u,hu,hu',e',hpos,hback⟩ := hn y e hpool
    refine mem_union_right _ (mem_image.mpr ⟨u,?_,hback.symm⟩)
    by_cases hub : u ∈ B ∪ E
    · apply mem_union_left
      rcases mem_union.mp hub with hb|he
      · have hde := hsep.resolve_left (fun hf => by simp [hf] at hb)
        apply mem_union_right
        apply mem_filter.mpr
        rw [← hback]
        exact ⟨hb,⟨⟨hyp,ho⟩,fun h => hyb (mem_union_right _ (hde ▸ h))⟩,
          fun h => hyb (mem_union_left _ h),e,e'.symm,hpos,hu⟩
      exact mem_union_left _ he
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

variable {L : ℕ}
lemma rich_extend_safe (hG : simple_graph_is_k_connected G k) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (ht : S.card < k) (hc : Limited G (Minus (Inside P C) D) (Available P) q)
    (hd : D.card ≤ q) (hq : 1 ≤ q)
    (l : G.Walk x y) (hl : l.IsPath) (ho : ∀ v ∈ l.support, v ∈ Minus (Inside P C) D)
    (hx : Access P x 0) :
    ∃ z, ∃ r : G.Walk z y, r.IsPath ∧ (∀ v ∈ r.support, v ∈ Minus (Inside P C) D) ∧
      Rich G S q z ∧ l.length ≤ r.length ∧ (r.length ≤ l.length → Rich G S q x) := by
  classical
  obtain ⟨u,b',Q,hQ,hv,hpos⟩ := hx
  obtain ⟨⟨hxp,hxo⟩,hxd⟩ := ho _ l.start_mem_support
  have hux : u = x := idx Q.start_mem_support ((hv _).mpr hxp) (by rw [pos_first]; omega)
  subst u
  let B := l.support.tail.toFinset
  obtain ⟨hB,hxb⟩ := track_tail hl ho
  have hsq : ∀ v, v ∈ S ↔ v ∈ Q.support ∧ v ∈ C.support := by
    simp only [hs,hv,implies_true]
  have hc' : Limited G (Minus (Inside Q C) D) (Available Q) q := by simpa only [Inside,hv,available_eq hv] using hc
  have hB' : TrackSet G (Minus (Inside Q C) D) B := by simpa only [Inside,hv,B] using hB
  obtain ⟨z,_,_,_,⟨p,hp⟩,hz,_⟩ := rotate_limited (E := D) hG hQ hr hsq he hxo
    (fun h => (mem_union.mp h).elim hxb hxd) hB' hd (.inr rfl) ht hc' hd hq
  let t := p.bypass
  have ht' : t.IsPath := p.bypass_isPath
  have hto : ∀ v ∈ t.support, v ∈ Minus (Inside P C) D ∧ v ∉ B := by
    intro v h
    obtain ⟨h1,h2,h3⟩ := hp _ (p.support_bypass_subset_support h)
    exact ⟨⟨⟨(hv _).mp h1,h2⟩,fun h => h3 (mem_union_right _ h)⟩,
      fun h => h3 (mem_union_left _ h)⟩
  have hj := join ht'.reverse hl (by
    intro v hv hw
    exact ((mem_support_iff l).mp hw).resolve_right (fun h =>
      (hto v (by simpa using hv)).2 (List.mem_toFinset.mpr h)))
  refine ⟨z,_,hj,?_,hz,by simp,?_⟩
  · intro v h
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at h
    exact h.elim (fun h => (hto _ h).1) (ho _)
  intro hlen
  rw [length_append,length_reverse] at hlen
  have hex : x = z := eq_of_length_eq_zero (p := t) (by omega)
  rwa [hex]

lemma both_safe (hG : simple_graph_is_k_connected G k) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (ht : S.card < k) (hc : Limited G (Minus (Inside P C) D) (Available P) q)
    (hd : D.card ≤ q) (hq : 1 ≤ q) (hm : Limit C S q L)
    (l : G.Walk x y) (hl : l.IsPath) (ho : ∀ v ∈ l.support, v ∈ Minus (Inside P C) D)
    (hx : Access P x 0) (hy : Access P y 0) (hL : L ≤ l.length+1) :
    l.length+1 = L ∧ Rich G S q x ∧ Rich G S q y := by
  obtain ⟨z,r,hp,hp',hz,h1,h2⟩ := rich_extend_safe hG hr hs he ht hc hd hq l hl ho hx
  obtain ⟨u,t,ht,ht',hu,h3,h4⟩ := rich_extend_safe hG hr hs he ht hc hd hq r.reverse hp.reverse
    (fun _ h => hp' _ (by simpa using h)) hy
  have h5 := hm t ht (fun _ h => (ht' _ h).1.2) hu hz
  rw [length_reverse] at h3 h4
  exact ⟨by omega,h2 (by omega),h4 (by omega)⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect Linear
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}
variable {L : ℕ}
def SafeLimit (P : G.Walk a b) (C : G.Walk c c) (S D : Finset V) (q L : ℕ) : Prop :=
  ∀ ⦃x y⦄ (l : G.Walk x y), l.IsPath → (∀ v ∈ l.support, v ∈ Minus (Inside P C) D) →
    Access P x 0 → Access P y 0 → L ≤ l.length+1 →
    l.length+1 = L ∧ Rich G S q x ∧ Rich G S q y


lemma safe_run {J : Finset V} (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support)
    (hd : SafeLimit P C S J q L) (hl : 1 ≤ L)
    {m : ℕ} (hy : Run P C m y) (havoid : ∀ v ∈ Window P m y, v ∉ J)
    (hy' : y ∈ S) (hreg : Regular R S L y)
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
  obtain ⟨hL',h5,h2⟩ := hd l hp (fun _ h => ⟨⟨(ho _ h).1,hy.1.2.2.2 _ (ho _ h)⟩,havoid _ (ho _ h)⟩) hx' hx (by omega)
  have he : m = L := by omega
  rw [← he]
  exact ⟨rfl,hy,har,hbr,hal,hbl,h2,h5⟩
end OP3440.Fans

namespace OP3440.Fans
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y z w u v : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {k q i j : ℕ} {S : Finset V} {T : Set V}

variable {L : ℕ} {W E : Finset V}

omit [Fintype V] in
lemma hit_small (P : G.Walk a b) (C : G.Walk c c) (S J : Finset V) :
    ∃ X : Finset V, X.card ≤ J.card ∧ ∀ y ∈ S, y ∉ X →
      ∀ m, Full P C m y → ∀ v ∈ Window P m y, v ∉ J := by
  classical
  let X := S.filter fun y => ∃ v ∈ J, ∃ m, Full P C m y ∧ v ∈ Window P m y
  refine ⟨X,?_,fun y hy hn m hm v hv h => hn (mem_filter.mpr ⟨hy,v,h,m,hm,hv⟩)⟩
  have hex : ∀ y : X, ∃ v ∈ J, ∃ m, Full P C m y.val ∧ v ∈ Window P m y.val :=
    fun y => (mem_filter.mp y.2).2
  choose f hf1 hf2 using hex
  let g : X → J := fun y => ⟨f y,hf1 y⟩
  have hi : Function.Injective g := by
    intro y z h
    obtain ⟨m,hy,_,h1,h2⟩ := hf2 y
    obtain ⟨n,hz,_,h3,h4⟩ := hf2 z
    have h0 : f y = f z := congrArg Subtype.val h
    rw [h0] at h1 h2
    apply Subtype.ext
    apply idx hy.1 hz.1
    rcases lt_trichotomy (pos P y.val) (pos P z.val) with h|h|h
    · exact (hz.2.2.2 y.val ⟨hy.1,h,by omega⟩ hy.2.1).elim
    · exact h
    exact (hy.2.2.2 z.val ⟨hz.1,h,by omega⟩ hz.2.1).elim
  simpa using Fintype.card_le_of_injective _ hi

lemma many_safe {J : Finset V} (hj : J.card ≤ q) (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (hk : 3000*q+10 ≤ k) (hsize : k ≤ S.card+98*q)
    (hl : 1 ≤ L) (hd : SafeLimit P C S J q L)
    (ha : Rich G S q a) (hb : Rich G S q b) (hE : E.card ≤ 400*q+1)
    (hE' : ∀ y ∈ S, y ∉ E → Regular R S L y) :
    ∃ W : Finset V, k ≤ W.card + 1300*q + 3 ∧
      (∀ y ∈ W, Bright P C S q L y ∧ 1 ≤ L) ∧
      (∀ y ∈ W, (y ∈ S ∧ y ∉ E) ∧ Lead P L y ∈ S ∧ Lead P L y ∉ E) := by
  classical
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hb
  obtain ⟨X,hX,hX'⟩ := hit_small P C S J
  let D := A ∪ B ∪ (E ∪ X)
  have hD : D.card ≤ 601*q+1 := by
    have := card_union_le A B
    have := card_union_le E X
    have := card_union_le (A ∪ B) (E ∪ X)
    unfold D
    omega
  obtain ⟨z,hz,hmin⟩ := exists_min_image S (pos P) (card_pos.mp (by omega))
  let U := S \ insert z D
  have hu : S.card ≤ U.card + (601*q+2) := by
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
    have hye : y ∉ E := fun h => hyd (mem_union_right _ (mem_union_left _ h))
    have hfe : f t ∉ E := fun h => hf (mem_union_right _ (mem_union_left _ h))
    obtain ⟨heq,hb'⟩ := safe_run h hr hsr hd hl (hm t)
      (hX' _ hys (fun h => hyd (mem_union_right _ (mem_union_right _ h))) _ (hm t).1) hys (hE' _ hys hye)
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


lemma fan_obstruction {D : Finset V} (hG : simple_graph_is_k_connected G k) (hk : 3000*q+10 ≤ k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support) (ht : S.card < k)
    (ha : Rich G S q a) (hb : Rich G S q b) (ho : a ∉ C.support)
    (hsize : k ≤ S.card+98*q) 
    (hc' : Limited G (Minus (Inside P C) D) (Available P) q) (hD : D.card ≤ q) (hq : 1 ≤ q) : False := by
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
  have hd : SafeLimit P C S D q L := fun _ _ l hp ho => both_safe hG hr hs hmem ht hc' hD hq hlim l hp ho
  obtain ⟨W,hw,hw',hK⟩ := many_safe hD h hr hs hmem hk hsize hl hd ha hb hE hE'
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

lemma fan_end {J : Finset V} (hG : simple_graph_is_k_connected G k) (h : Detour P) (hr : Long R)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (he : ∀ v, v ∈ R.support ↔ v ∈ C.support)
    (ht : S.card < k) (hc : Limited G (Minus (Inside P C) J) (Available P) q)
    (hj : J.card ≤ q) (hqq : 1 ≤ q) :
    ∃ (x : V) (Q : G.Walk x b), Detour Q ∧ (∀ v, v ∈ Q.support ↔ v ∈ P.support) ∧
      x ∉ C.support ∧ Rich G S q x ∧ k ≤ S.card+98*q := by
  obtain ⟨u,L,hL,_,hu,hp⟩ := detour_out hG h hs ht
  have hs' : ∀ v, v ∈ S ↔ v ∈ L.support ∧ v ∈ C.support := by
    simp only [hs,hp,implies_true]
  have hc' : Limited G (Minus (Inside L C) J) (Available L) q := by simpa only [Inside,hp,available_eq hp] using hc
  obtain ⟨x,Q,hQ,hq,hx,hh,h1⟩ := rotate_limited (B := ∅) (E := ∅) hG hL hr hs' he hu
    (by simp) (.inl rfl) (by simp) (.inl rfl) ht hc' hj hqq
  exact ⟨_,_,hQ,fun v => (hq v).trans (hp v),(region_end hx).2.1,hh,h1⟩

lemma fan_case {J : Finset V} (hG : simple_graph_is_k_connected G k) (hk : 3000*q+10 ≤ k)
    (hC : C.IsCycle) (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (h : Detour P)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ C.support)
    (ht : S.card < k) (hc : Limited G (Minus (Inside P C) J) (Available P) q)
    (hj : J.card ≤ q) (hqq : 1 ≤ q) : False := by
  have he := length_dropLast_add_one hC.not_nil
  have hm := edge_max (adj_penultimate hC.not_nil) he (by
    have := op3440_k_connected_longest_cycle_length_gt G k (by omega) hG C hC hmax
    omega) hmax
  let R := C.dropLast
  have hr : Long R := ⟨hC.isPath_dropLast,hm⟩
  have hmem : ∀ v, v ∈ R.support ↔ v ∈ C.support := mem_dl hC
  obtain ⟨x,Q,hq,hv,_,hx,hsize⟩ := fan_end hG h hr hs hmem ht hc hj hqq
  have hs' : ∀ v, v ∈ S ↔ v ∈ Q.reverse.support ∧ v ∈ C.support := by
    simp only [hs,hv,support_reverse,List.mem_reverse,implies_true]
  have hc' : Limited G (Minus (Inside Q.reverse C) J) (Available Q.reverse) q := by
    have hvR : ∀ v, v ∈ Q.reverse.support ↔ v ∈ P.support := fun v => by simpa using hv v
    simpa only [Inside,hvR,available_eq hvR] using hc
  obtain ⟨z,D,hD,hv',hz,hrz,_⟩ := fan_end hG hq.rev hr hs' hmem ht hc' hj hqq
  have hsD : ∀ v, v ∈ S ↔ v ∈ D.support ∧ v ∈ C.support := by
    simp only [hs',hv',implies_true]
  have hcD : Limited G (Minus (Inside D C) J) (Available D) q := by simpa only [Inside,hv',available_eq hv'] using hc'
  exact fan_obstruction hG hk hC hmax hD hsD ht hrz hx hz hsize hcD hj hqq

end OP3440.Fans

theorem op3440_mixed_intersection_exterior_fans {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (q : ℕ) (hq : 1 ≤ q) (hk : 3000*q+10 ≤ k)
    (ht : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard < k)
    (J : Finset V) (hj : J.card ≤ q) :
    ∃ x a b : V, ∃ p : G.Walk a b, ∃ U : Finset V,
      (x ∈ P.support ∧ x ∉ C.support) ∧ x ∉ J ∧
      (∃ y : V, ∃ Q : G.Walk x y, Q.IsPath ∧ Q.length = P.length ∧
        ∀ v, v ∈ Q.support ↔ v ∈ P.support) ∧
      p.IsPath ∧ (∀ z ∈ p.support, (z ∈ P.support ∧ z ∉ C.support) ∧ z ∉ J) ∧
      x ∉ p.support ∧ (∀ z ∈ U, z ∈ p.support) ∧ 2*q < U.card ∧
      ((∀ z ∈ U, G.Adj x z) ∨
        ∃ f : V → V, Set.InjOn f (U : Set V) ∧ ∀ z ∈ U,
          ((f z ∈ P.support ∧ f z ∉ C.support) ∧ f z ∉ J) ∧ f z ∉ p.support ∧
          G.Adj x (f z) ∧ G.Adj (f z) z) := by
  classical
  let S : Finset V := P.support.toFinset ∩ C.support.toFinset
  have hS : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have heq : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [hS]
  rw [heq] at ht
  by_contra hn
  refine OP3440.Fans.fan_case (P := P) hG hk hC hCmax ⟨hP,hPmax⟩ hS ht ?_ hj hq
  intro x hx hx' B hb hxb U hu hf
  rcases hb with he|⟨a,b,p,hp,ho,hB⟩
  · exact (Finset.card_le_card hu).trans (by simp [he])
  by_contra! hlt
  apply hn
  obtain ⟨y,Q,hQ,hv⟩ := hx'
  refine ⟨x,a,b,p,U,hx.1,hx.2,⟨y,Q,hQ.1,le_antisymm (hPmax _ _ Q hQ.1) (hQ.2 _ _ P hP),hv⟩,hp,ho,fun h => hxb ((hB _).mp h),
    fun _ h => (hB _).mpr (hu h),hlt,?_⟩
  rcases hf with h|⟨f,hi,hf⟩
  · exact .inl h
  refine .inr ⟨f,hi,?_⟩
  intro v hv
  obtain ⟨h1,h2,h3⟩ := hf v hv
  exact ⟨h1,fun h => h2 ((hB _).mp h),h3⟩
