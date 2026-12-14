import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedSet
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440WeightedTwoLegs
import AFTD.Kb.Tcs.Op3440ScoredExteriorCircumference
import AFTD.Kb.Tcs.Op3440TwoExteriorSetsCircumference
import AFTD.Kb.Tcs.Op3440LayerInterpolation
import AFTD.Kb.Tcs.Op3440LayerBudget
import AFTD.Kb.Tcs.Op3440HeightSum
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F

/-!
# op3440_paired_endpoint_scores

Topic: graphs   Node: 791e927b8d58

Provenance: helper lemma. Attachment lemma for OP-3440, arXiv:2612.14683, Conjecture 1. Merges op3440_two_exterior_sets_circumference and op3440_scored_exterior_circumference, allowing independent boundary sets.

Let C be a longest cycle in a finite k-connected graph with k≥2. Two sets T,U outside C have boundary sets D,E respectively. Each set misses its boundary, and each edge leaving it goes to the cycle or its boundary. For (T,D,W,s,h,n) and (U,E,Z,t,r,m) impose the following hypotheses, stated for the first tuple. Scores and parameters are nonnegative integers. Write K=k−|D|≥2. Require 2≤n≤|T| and s+2h+2≤2n. For every i from 0 to h−1 there are at least n vertices of T with score W above i. Each distinct pair x,y in T admits a simple path within T of length at least s+W(x)+W(y). Define the contribution as K(s+2h+2) minus twice the sum over those i of the minimum of K and the number of elements of T scoring at most i. In addition each x in T and y in U admit a simple path outside C of length at least s+h+W(x)+t+r+Z(y)+2. Then C has length at least the sum of the two contributions.
-/

namespace OP3440.Fans.Strong.Paired.Offset
open SimpleGraph SimpleGraph.Walk Finset Rect Layer.Tower
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {R : G.Walk c d} {C : G.Walk c c} {P : G.Walk a b} {k n m s t h r : ℕ}
  {T U A B D S X Y Z : Finset V} {f g j : V → V} {W : V → ℕ}


def extra (A Y Z : Finset V) (j : V → V) (x : V) :=
  (if j x ∈ A \ Y then 0 else 1 : ℕ) + (if x ∈ Z then 1 else 0 : ℕ)

lemma cyclic (hY : Y ⊆ A) (hB : B ⊆ A) (hZ : Z ⊆ Y) (hZB : Z ⊆ B)
    (hi : Set.InjOn j ↑A)
    (he : ∀ x ∈ A, x ∉ B → j x ∈ A ∧ (x ∈ Y ↔ j x ∈ Y)) :
    2*Z.card ≤ ∑ x ∈ B, extra A Y Z j x ∧
    Y.card+Z.card ≤ (∑ x ∈ B, extra A Y Z j x) + (A.card-B.card) := by
  classical
  let f := fun x => if x ∈ A \ Y then 0 else (1 : ℕ)
  let g := fun x => if x ∈ Y then 1 else (0 : ℕ)
  have h1 : ∑ x ∈ A, g x ≤ ∑ x ∈ A, f (j x) := by
    have hc : A.filter (fun x => x ∈ Y) = Y := by
      ext x; exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hY h,h⟩⟩
    unfold g
    rw [← sum_filter,hc,sum_const,smul_eq_mul,mul_one,← sum_image hi]
    have h2 := card_le_card_sdiff_add_card (s := A.image j) (t := A \ Y)
    rw [card_sdiff_of_subset hY,card_image_of_injOn hi] at h2
    have h3 : ∑ x ∈ A.image j, f x = (A.image j \ (A \ Y)).card := by
      have hh : f = fun x => if x ∉ A \ Y then 1 else 0 := by funext x; unfold f; split_ifs <;> tauto
      have he' : (A.image j).filter (fun x => x ∉ A \ Y) = A.image j \ (A \ Y) := by
        ext x; simp
      rw [hh,← sum_filter,he',sum_const,smul_eq_mul,mul_one]
    rw [h3]
    have := card_le_card hY
    omega
  have h2 : ∑ x ∈ A \ B, g x = ∑ x ∈ A \ B, f (j x) := by
    refine sum_congr rfl ?_
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hj,he'⟩ := he _ hx hn
    simp [f,g,he',hj]
  have h3 : ∑ x ∈ B, g x ≤ ∑ x ∈ B, f (j x) := by
    rw [← sum_sdiff (f := g) hB,← sum_sdiff (f := fun x => f (j x)) hB,h2] at h1
    exact Nat.le_of_add_le_add_left h1
  have h4 : Z.card ≤ ∑ x ∈ B, g x := by
    have h' : Z ⊆ B.filter (fun x => x ∈ Y) := fun _ h => mem_filter.mpr ⟨hZB h,hZ h⟩
    unfold g
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact card_le_card h'
  have h5 : Y.card ≤ (∑ x ∈ B, g x) + (A.card-B.card) := by
    have h' : Y ⊆ B.filter (fun x => x ∈ Y) ∪ (A \ B) := by
      intro x hx
      by_cases hh : x ∈ B
      · exact mem_union_left _ (mem_filter.mpr ⟨hh,hx⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hY hx,hh⟩)
    have := (card_le_card h').trans (card_union_le _ _)
    rw [card_sdiff_of_subset hB] at this
    unfold g
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact this
  have h6 : ∑ x ∈ B, extra A Y Z j x = (∑ x ∈ B, f (j x))+Z.card := by
    have he' : B.filter (fun x => x ∈ Z) = Z := by
      ext x; exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hZB h,h⟩⟩
    unfold extra
    rw [sum_add_distrib,← sum_filter,he',sum_const,smul_eq_mul,mul_one]
  rw [h6]
  omega

def Marker (T : Finset V) (R : G.Walk c d) (f : V → V) :=
  (∀ x ∈ Ends T R, ∀ v ∈ T, G.Adj v x → f x = v ∨ f x = x) ∧
  ∀ x ∈ Ends T R, ∀ y ∈ Ends T R, f x ≠ f y →
      ∃ u ∈ T, ∃ v ∈ T, G.Adj u x ∧ G.Adj v y ∧ u ≠ v

lemma common (ht : ∀ v ∈ T, v ∉ R.support) (hf : Marker T R f)
    (hx : x ∈ Ends T R) (hy : y ∈ Ends T R) (hn : x ≠ y) (he : f x = f y)
    (ha : a ∈ T) (hb : b ∈ T) (ex : G.Adj a x) (ey : G.Adj b y) : a = b := by
  have h1 : a ≠ y := fun e => ht a ha (e.symm ▸ (ends_iff.mp hy).1)
  have h2 : b ≠ x := fun e => ht b hb (e.symm ▸ (ends_iff.mp hx).1)
  rcases hf.1 x hx _ ha ex with h|h <;> rcases hf.1 y hy _ hb ey with h'|h' <;> grind

lemma same (ht : ∀ v ∈ T, v ∉ R.support) (hf : Marker T R f)
    (hx : x ∈ Ends T R) (hy : y ∈ Ends T R) (hn : x ≠ y) (he : f x = f y)
    (ha : A ⊆ T) (hx' : x ∈ Ends A R) : y ∈ Ends A R := by
  obtain ⟨_,a,ha',ex⟩ := ends_iff.mp hx'
  obtain ⟨hy',b,hb,ey⟩ := ends_iff.mp hy
  have hab := common ht hf hx hy hn he (ha ha') hb ex ey
  exact ends_iff.mpr ⟨hy',b,hab ▸ ha',ey⟩

lemma fewer (hT : Side R T D) (ha : A ⊆ T) : Side R A (D ∪ (T \ A)) := by
  refine ⟨fun _ h => hT.away _ (ha h),?_,?_⟩
  · intro v hv he
    exact (mem_union.mp he).elim (hT.outside _ (ha hv)) (fun h => (mem_sdiff.mp h).2 hv)
  intro v hv w e
  rcases hT.exits _ (ha hv) _ e with h|h|h
  · by_cases hw : w ∈ A
    · exact .inl hw
    exact .inr (.inr (mem_union_right _ (mem_sdiff.mpr ⟨h,hw⟩)))
  · exact .inr (.inl h)
  exact .inr (.inr (mem_union_left _ h))

lemma monotone (ha : A ⊆ T) : Ends A R ⊆ Ends T R := by
  intro x hx
  obtain ⟨hx,a,ha',e⟩ := ends_iff.mp hx
  exact ends_iff.mpr ⟨hx,a,ha ha',e⟩

variable [Fintype V]

lemma distinct (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (hT : Side R T D) (hd : 2 ≤ k-D.card) (ht : 2 ≤ T.card) (hf : Marker T R f) :
    2 ≤ ((Ends T R).image f).card := by
  by_contra! h
  have h1 := card_le_card (full_cover hG hr hk hT hf.1 (lt_of_lt_of_le h hd))
  omega

lemma pay (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (hT : Side R T D) (hd : 2 ≤ k-D.card) (ha : A ⊆ T)
    (hn : 2 ≤ n) (ht : n ≤ A.card) (hf : Marker T R f) (hg : Marker A R g)
    (hX : ∀ x ∈ X, x ∈ R.support) (htx : Ends T R ⊆ X)
    (hj : ∀ x ∈ X, j x ∈ X ∧ ∀ y ∈ X, span R x (j x) ≤ span R x y)
    (hi : Set.InjOn j ↑X) (he : ∀ x ∈ X, x ≠ j x) :
    2*n*(k-D.card-(T \ A).card) ≤ n *
      (∑ x ∈ switches X (Ends T R) f j, extra (Ends T R) (Ends A R)
        (switches X (Ends A R) g j) j x) + 2*((Ends T R).card-(switches X (Ends T R) f j).card) := by
  classical
  let E := Ends T R
  let Y := Ends A R
  let B := switches X E f j
  let Z := switches X Y g j
  have hy : Y ⊆ E := monotone ha
  have hb : B ⊆ E := filter_subset _ _
  have hz : Z ⊆ Y := filter_subset _ _
  have h1 (x) (hx : x ∈ E) (hn' : x ∉ B) : j x ∈ E ∧ f x = f (j x) := by
    by_contra! h
    refine hn' (mem_filter.mpr ⟨hx,?_⟩)
    by_cases hh : j x ∈ E
    · exact .inr (h hh)
    exact .inl hh
  have h2 (x) (hx : x ∈ E) (hn' : x ∉ B) : j x ∈ E ∧ (x ∈ Y ↔ j x ∈ Y) := by
    obtain ⟨hy',hf'⟩ := h1 _ hx hn'
    exact ⟨hy',same hT.away hf hx hy' (he _ (htx hx)) hf' ha,
      same hT.away hf hy' hx (he _ (htx hx)).symm hf'.symm ha⟩
  have h3 : Z ⊆ B := by
    intro x hx
    have hx' := hz hx
    by_contra hh
    obtain ⟨hy',hf'⟩ := h1 _ (hy hx') hh
    have hj' := (h2 _ (hy hx') hh).2.mp hx'
    obtain ⟨u,hu,v,hv,ex,ey,hne⟩ := hg.2 _ hx' _ hj'
      ((mem_filter.mp hx).2.resolve_left (not_not.mpr hj'))
    exact hne (common hT.away hf (hy hx') hy' (he _ (htx (hy hx'))) hf' (ha hu) (ha hv) ex ey)
  have H := cyclic hy hb hz h3 (hi.mono (show (↑E : Set V) ⊆ ↑X from htx)) h2
  have hnE : 2 ≤ (E.image f).card := distinct hG hr hk hT hd (hn.trans ht |>.trans (card_le_card ha)) hf
  have hnX := hnE.trans (card_image_le.trans (card_le_card htx))
  let p := ∑ x ∈ B, extra E Y Z j x
  refine op3440_layer_interpolation n _ Y.card Z.card _ p hn H.1 H.2 ?_ ?_
  · intro h
    have heq : k-(D ∪ (T \ A)).card = k-D.card-(T \ A).card := by
      rw [card_union_of_disjoint (Finset.disjoint_left.mpr (fun v hv hw =>
        hT.outside _ (mem_sdiff.mp hw).1 hv)), Nat.sub_sub]
    rw [← heq] at h ⊢
    exact price hG hr hk (fewer hT ha) hn ht hX (hy.trans htx) hnX (.inr h) hg.1 hj
  intro hl
  by_cases hh : ∀ x ∈ Y, ∃ z ∈ X, z ∉ Y ∨ g x ≠ g z
  · left
    have hD := switch_count hX g j (hy.trans htx) hj hh
    have hv : Y.Nonempty := by
      by_contra h
      have h0 : (Y.image g).card = 0 := card_eq_zero.mpr (by simp [not_nonempty_iff_eq_empty.mp h])
      have hc : (Y.image g).card < k-(D ∪ (T \ A)).card := by
        have := card_union_le D (T \ A)
        omega
      have := card_le_card (full_cover hG hr hk (fewer hT ha) hg.1 hc)
      change A.card ≤ (Y.image g).card at this
      omega
    exact (card_pos.mpr (hv.image g)).trans_le hD
  push Not at hh
  obtain ⟨x,hx,hh'⟩ := hh
  have h4 : Y = E := Subset.antisymm hy (fun _ h => (hh' _ (htx h)).1)
  have h5 : 2 ≤ B.card := by
    apply hnE.trans
    apply switch_count hX f j htx hj
    intro z hz
    by_contra! heq
    have hi' : E.image f ⊆ {f z} := by
      intro t ht
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
      exact mem_singleton.mpr (heq _ (htx hw)).2.symm
    have := card_le_card hi'
    rw [card_singleton] at this
    omega
  have := card_le_card hb
  have := congrArg card h4
  right
  change 2*Z.card ≤ p ∧ Y.card+Z.card ≤ p+(E.card-B.card) at H
  omega
end OP3440.Fans.Strong.Paired.Offset


namespace OP3440.Fans.Strong.Paired.Offset
open SimpleGraph SimpleGraph.Walk Finset Rect Layer.Tower
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {R : G.Walk c d} {C : G.Walk c c} {P : G.Walk a b} {k n m s t h r : ℕ}
  {T U A B D S X Y Z : Finset V} {f g j : V → V} {W : V → ℕ}


lemma edge_leg (ht : ∀ v ∈ T, v ∉ R.support) (ha : a ∈ T)
    (hx : x ∈ R.support) (e : G.Adj a x) : Leg T R e.toWalk := by
  refine ⟨ha,hx,by simp [e.ne],?_,?_⟩
  · intro z hz h
    have h' : z = a ∨ z = x := by simpa using hz
    exact h'.resolve_right (fun he => ht _ h (he.symm ▸ hx))
  intro z hz h
  have h' : z = a ∨ z = x := by simpa using hz
  exact h'.resolve_left (fun he => ht _ ha (he ▸ h))

lemma edge_duo (ht : ∀ v ∈ T, v ∉ R.support)
    (hx : x ∈ R.support) (hy : y ∈ R.support) (hn : x ≠ y)
    (ha : a ∈ T) (hb : b ∈ T) (ex : G.Adj a x) (ey : G.Adj b y) (hne : a ≠ b) :
    Duo T R x y a b := by
  have ha' : a ≠ y := fun e => ht _ ha (e.symm ▸ hy)
  have hb' : b ≠ x := fun e => ht _ hb (e.symm ▸ hx)
  refine ⟨_,_,edge_leg ht ha hx ex,edge_leg ht hb hy ey,?_⟩
  intro z hz hz'
  have h1 : z = a ∨ z = x := by simpa using hz
  have h2 : z = b ∨ z = y := by simpa using hz'
  grind

lemma local_step (ht : ∀ v ∈ T, v ∉ R.support) (hx : x ∈ Ends T R)
    (hy : j x ∈ Ends T R) (hn : x ≠ j x)
    (i : ℕ) (hg : Marker (tier T W i) R g) (X : Finset V) :
    let D := Ends (tier T W i) R
    let q := extra (Ends T R) D (switches X D g j) j x
    q ≤ 2 ∧ (1 ≤ q → ∃ u, Solo T R x (j x) u ∧ i < W u) ∧
      (2 ≤ q → ∃ a b, Duo T R x (j x) a b ∧ i < min (W a) (W b)) := by
  intro D q
  have hs : x ∈ switches X D g j ↔ x ∈ D ∧ (j x ∉ D ∨ g x ≠ g (j x)) := mem_filter
  have hx' := (ends_iff.mp hx).1
  have hy' := (ends_iff.mp hy).1
  have h1 : q ≤ 2 := by unfold q extra; split_ifs <;> omega
  refine ⟨h1,?_,?_⟩
  · intro hh
    by_cases h : j x ∈ D
    · obtain ⟨_,a,ha,e⟩ := ends_iff.mp h
      obtain ⟨ha,ha'⟩ := mem_filter.mp ha
      exact ⟨a,⟨j x,.inr rfl,_,edge_leg ht ha hy' e⟩,ha'⟩
    have h' : x ∈ switches X D g j := by
      by_contra he
      unfold q extra at hh
      rw [if_pos (mem_sdiff.mpr ⟨hy,h⟩),if_neg he] at hh
      omega
    obtain ⟨_,a,ha,e⟩ := ends_iff.mp (hs.mp h').1
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    exact ⟨a,⟨x,.inl rfl,_,edge_leg ht ha hx' e⟩,ha'⟩
  intro hh
  have h : j x ∈ D := by
    by_contra he
    unfold q extra at hh
    rw [if_pos (mem_sdiff.mpr ⟨hy,he⟩)] at hh
    split at hh <;> omega
  have h' : x ∈ switches X D g j := by
    by_contra he
    unfold q extra at hh
    rw [if_neg he] at hh
    split at hh <;> omega
  obtain ⟨hxD,hg'⟩ := hs.mp h'
  obtain ⟨a,ha,b,hb,e,e',hab⟩ := hg.2 _ hxD _ h (hg'.resolve_left (not_not.mpr h))
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  exact ⟨a,b,edge_duo ht hx' hy' hn ha hb e e' hab,lt_min ha' hb'⟩

noncomputable def dues (X T : Finset V) (R : G.Walk c d) (W : V → ℕ) (g : ℕ → V → V)
    (j : V → V) (x : V) (i : ℕ) :=
  let Y := Ends (tier T W i) R
  extra (Ends T R) Y (switches X Y (g i) j) j x

lemma cap (X : Finset V) (W : V → ℕ) (g : ℕ → V → V) (h : ℕ)
    (hz : z ∈ Ends T R) (he : z = x ∨ z = j x) :
    ∃ u ∈ T, G.Adj u z ∧ (∑ i ∈ range h, dues X T R W g j x i) ≤ h + W u := by
  classical
  obtain ⟨hz,a,ha,e⟩ := ends_iff.mp hz
  let U := T.filter fun u => G.Adj u z
  obtain ⟨u,hu,hm⟩ := exists_max_image U W ⟨a,mem_filter.mpr ⟨ha,e⟩⟩
  refine ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,?_⟩
  apply le_trans (b := h + min (W u) h) _ (by omega)
  have h2 (i) (hi : 2 ≤ dues X T R W g j x i) : z ∈ Ends (tier T W i) R := by
    unfold dues extra at hi
    dsimp only at hi
    rcases he with h'|h'
    · rw [h']
      have hX : x ∈ switches X (Ends (tier T W i) R) (g i) j := by
        by_contra hn
        rw [if_neg hn] at hi
        split at hi <;> omega
      exact (mem_filter.mp hX).1
    rw [h']
    by_contra hn
    rw [if_pos (mem_sdiff.mpr ⟨ends_iff.mpr ⟨h' ▸ hz,a,ha,h' ▸ e⟩,hn⟩)] at hi
    split at hi <;> omega
  refine op3440_height_sum _ _ _ le_rfl (min_le_right _ _) _ ?_
    (fun i hi _ => mem_range.mp hi) ?_
  · intro i hi
    dsimp only [dues,extra]
    split_ifs <;> omega
  intro i hi hh
  obtain ⟨_,v,hv,ev⟩ := ends_iff.mp (h2 i hh)
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  exact lt_min (hv'.trans_le (hm _ (mem_filter.mpr ⟨hv,ev⟩))) (mem_range.mp hi)

def Allows (T : Finset V) (G : SimpleGraph V) (W : V → ℕ) (s h l : ℕ) (x : V) : Prop :=
  ∃ u ∈ T, G.Adj u x ∧ l ≤ s+2+h+W u

def Bill (T : Finset V) (R : G.Walk c d) (W : V → ℕ) (s h l : ℕ) (x y : V) : Prop :=
  (x ∉ Ends T R → l = 0) ∧
  (x ∈ Ends T R → Allows T G W s h l x) ∧
  (y ∈ Ends T R → Allows T G W s h l y) ∧
  (x ∈ Ends T R → y ∈ Ends T R → l ≤ span R x y)

variable [Fintype V]

lemma charge (hr : Long R)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (ht : ∀ v ∈ T, v ∉ R.support) (hl : Scores G T W s)
    (hf : Marker T R f) (g : ℕ → V → V) (hg : ∀ i, Marker (tier T W i) R (g i))
    (hn : x ≠ j x) (X : Finset V) (h : ℕ) :
    Bill T R W s h (if x ∈ Ends T R then 2 + (if x ∈ switches X (Ends T R) f j
      then s+∑ i ∈ range h, dues X T R W g j x i else 0) else 0) x (j x) := by
  let A := Ends T R
  let B := switches X A f j
  let l := if x ∈ A then 2+(if x ∈ B then s+∑ i ∈ range h, dues X T R W g j x i else 0) else 0
  have ha (z) (hz : z ∈ A) (he : z = x ∨ z = j x) : Allows T G W s h l z := by
    obtain ⟨u,hu,eu,hle⟩ := cap X W g h hz he
    refine ⟨u,hu,eu,?_⟩
    unfold l
    split_ifs <;> omega
  refine ⟨fun hn => if_neg hn,fun h => ha _ h (.inl rfl),fun h => ha _ h (.inr rfl),?_⟩
  intro hx hy
  rw [if_pos hx]
  have hx' := (ends_iff.mp hx).1
  have hy' := (ends_iff.mp hy).1
  split
  next hb =>
    obtain ⟨u,hu,v,hv,ex,ey,he⟩ := hf.2 _ hx _ hy ((mem_filter.mp hb).2.resolve_left (not_not.mpr hy))
    have hj := max_score ht hl (edge_duo ht hx' hy' hn hu hv ex ey he) h
      (dues X T R W g j x) (fun i => local_step ht hx hy hn i (hg i) X)
    rw [Nat.add_comm]
    exact span_jump hr hm hx' hy' hn hj
  have hL : Linked G T 0 := by
    intro u hu v hv he
    obtain ⟨p,hp,hw,-⟩ := hl _ hu _ hv he
    exact ⟨p,hp,hw,Nat.zero_le _⟩
  have hh : Ends T R ⊆ Gates T R := by
    intro z hz
    obtain ⟨hz,u,hu,e⟩ := ends_iff.mp hz
    exact gate_iff.mpr ⟨hz,u,e.toWalk,hu,(edge_leg ht hu hz e).right⟩
  exact span_jump hr hm hx' hy' hn (short_jump ht hL (hh hx) (hh hy) hn)


def load (T : Finset V) (W : V → ℕ) (h k : ℕ) :=
  2 * ∑ i ∈ range h, min k (T \ tier T W i).card

structure Wing (R : G.Walk c d) (T D : Finset V) (W : V → ℕ) (s h n : ℕ) : Prop where
  side : Side R T D
  scores : Scores G T W s
  num : 2 ≤ n
  size : n ≤ T.card
  base : s+2*h+2 ≤ 2*n
  tiers : ∀ i ∈ range h, n ≤ (tier T W i).card

lemma width (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (ht : Wing R T D W s h n) (hd : 2 ≤ k-D.card) : 2 ≤ (Ends T R).card := by
  obtain ⟨f,hf,hf'⟩ := select T R
  exact (distinct hG hr hk ht.side hd (ht.num.trans ht.size) (f := f) ⟨hf,hf'⟩).trans card_image_le

lemma bill_sum (hG : simple_graph_is_k_connected G k) (hr : Long R) (hk : k ≤ R.length+1)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (ht : Wing R T D W s h n) (hd : 2 ≤ k-D.card)
    (hX : ∀ x ∈ X, x ∈ R.support) (htx : Ends T R ⊆ X)
    (hj : ∀ x ∈ X, j x ∈ X ∧ ∀ y ∈ X, span R x (j x) ≤ span R x y)
    (hi : Set.InjOn j ↑X) (he : ∀ x ∈ X, x ≠ j x) :
    ∃ l : V → ℕ, (∀ x ∈ X, Bill T R W s h (l x) x (j x)) ∧
      (s+2*h+2)*(k-D.card) ≤ (∑ x ∈ X, l x) + load T W h (k-D.card) := by
  classical
  obtain ⟨f,hf,hf'⟩ := select T R
  choose g hg hg' using fun i => select (tier T W i) R
  let A := Ends T R
  let B := switches X A f j
  let F := dues X T R W g j
  let l := fun x => if x ∈ A then 2+(if x ∈ B then s+∑ i ∈ range h, F x i else 0) else 0
  let p := fun i => ∑ x ∈ B, F x i
  have hB : B ⊆ A := filter_subset _ _
  have hfm : Marker T R f := ⟨hf,hf'⟩
  have hgm (i) : Marker (tier T W i) R (g i) := ⟨hg i,hg' i⟩
  have hsize := (width hG hr.1 hk ht hd).trans (card_le_card htx)
  have h0 := price hG hr.1 hk ht.side ht.num ht.size hX htx hsize (.inr hd) hf hj
  refine ⟨l,fun _ hx => charge hr hm ht.side.away ht.scores hfm g hgm (he _ hx) X h,?_⟩
  unfold load
  refine op3440_layer_budget n s h A.card B.card (k-D.card) _
    (fun i => min (k-D.card) (T \ tier T W i).card) p ht.num ht.base (card_le_card hB) h0 ?_ ?_
  · intro i hi'
    have h1 := pay hG hr.1 hk ht.side hd (filter_subset _ _) ht.num (ht.tiers i hi')
      hfm (hgm i) hX htx hj hi he
    rw [show k-D.card - min (k-D.card) (T \ tier T W i).card =
      k-D.card - (T \ tier T W i).card by omega]
    exact h1
  have hA : X.filter (fun x => x ∈ A) = A := by
    ext x; exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨htx h,h⟩⟩
  have hB' : A.filter (fun x => x ∈ B) = B := by
    ext x; exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hB h,h⟩⟩
  unfold l p
  rw [← sum_filter,hA,sum_add_distrib,← sum_filter,hB',sum_add_distrib,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,sum_comm (s := B),
    Nat.mul_comm 2 A.card,Nat.mul_comm s B.card,Nat.add_assoc]

end OP3440.Fans.Strong.Paired.Offset


namespace OP3440.Fans.Strong.Paired.Offset
open SimpleGraph SimpleGraph.Walk Finset Rect Layer.Tower
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {R : G.Walk c d} {C : G.Walk c c} {P : G.Walk a b} {k n m s t h r : ℕ}
  {T U A B D S X Y Z : Finset V} {f g j : V → V} {W : V → ℕ}


variable {W' : V → ℕ} {D' : Finset V}

def Cross (R : G.Walk c d) (T U : Finset V) (W W' : V → ℕ) (s h t r : ℕ) :=
  ∀ u ∈ T, ∀ v ∈ U, ∃ p : G.Walk u v, p.IsPath ∧ (∀ z ∈ p.support, z ∉ R.support) ∧
    s+h+W u + (t+r+W' v) + 2 ≤ p.length

lemma traverse (hc : Cross R T U W W' s h t r) (hr : Long R)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (hx : x ∈ R.support) (hy : y ∈ R.support) (hn : x ≠ y)
    (h1 : Allows T G W s h n x) (h2 : Allows U G W' t r m y) :
    n+m ≤ span R x y ∧ n+m ≤ span R y x := by
  obtain ⟨u,hu,ex,hn'⟩ := h1
  obtain ⟨v,hv,ey,hm'⟩ := h2
  obtain ⟨p,hp,h0,hL⟩ := hc u hu v hv
  have hJ := direct_jump hp h0 hn hx hy ex ey hL
  constructor
  · have := span_jump hr hm hx hy hn hJ; omega
  have := span_jump hr hm hy hx hn.symm hJ.rev; omega

lemma merge (hc : Cross R T U W W' s h t r) (hr : Long R)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (hx : x ∈ Ends T R ∪ Ends U R) (hy : y ∈ Ends T R ∪ Ends U R) (hn : x ≠ y)
    (hl : Bill T R W s h n x y) (hg : Bill U R W' t r m x y) :
    n+m ≤ span R x y := by
  have hrX : ∀ z ∈ Ends T R ∪ Ends U R, z ∈ R.support := by
    intro z hz
    rcases mem_union.mp hz with h|h <;> exact (ends_iff.mp h).1
  by_cases h1 : x ∈ Ends T R
  · by_cases h2 : y ∈ Ends U R
    · exact (traverse hc hr hm (hrX _ hx) (hrX _ hy) hn (hl.2.1 h1) (hg.2.2.1 h2)).1
    have h3 := (mem_union.mp hy).resolve_right h2
    by_cases h4 : x ∈ Ends U R
    · exact (traverse hc hr hm (hrX _ hy) (hrX _ hx) hn.symm (hl.2.2.1 h3) (hg.2.1 h4)).2
    rw [hg.1 h4,add_zero]
    exact hl.2.2.2 h1 h3
  have h2 := (mem_union.mp hx).resolve_left h1
  rcases mem_union.mp hy with h3|h3
  · exact (traverse hc hr hm (hrX _ hy) (hrX _ hx) hn.symm (hl.2.2.1 h3) (hg.2.1 h2)).2
  rw [hl.1 h1,zero_add]
  exact hg.2.2.2 h2 h3

variable [Fintype V]

lemma joint (hG : simple_graph_is_k_connected G k) (hr : Long R) (hk : k ≤ R.length+1)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (hT : Wing R T D W s h n) (hd : 2 ≤ k-D.card)
    (hU : Wing R U D' W' t r m) (hd' : 2 ≤ k-D'.card)
    (hc : Cross R T U W W' s h t r) :
    (s+2*h+2)*(k-D.card) + (t+2*r+2)*(k-D'.card) ≤
      R.length+1 + load T W h (k-D.card) + load U W' r (k-D'.card) := by
  let X := Ends T R ∪ Ends U R
  have hx : ∀ x ∈ X, x ∈ R.support := by
    intro x hx
    rcases mem_union.mp hx with h|h <;> exact (ends_iff.mp h).1
  have ht : Ends T R ⊆ X := subset_union_left
  have hu : Ends U R ⊆ X := subset_union_right
  have hn := (width hG hr.1 hk hT hd).trans (card_le_card ht)
  obtain ⟨j,hj,he,hi⟩ := next_map hx hn
  obtain ⟨l,hl,hl'⟩ := bill_sum hG hr hk hm hT hd hx ht hj hi he
  obtain ⟨q,hq,hq'⟩ := bill_sum hG hr hk hm hU hd' hx hu hj hi he
  have h1 := span_count hx (fun x => l x + q x) (fun x h y hy =>
    (merge hc hr hm h (hj x h).1 (he x h) (hl _ h) (hq _ h)).trans ((hj _ h).2 y hy))
  rw [sum_add_distrib] at h1
  omega

lemma opened (hc : C.IsCycle) (ht : Wing C T D W s h n) : Wing C.dropLast T D W s h n := by
  refine ⟨⟨?_,ht.side.outside,?_⟩,ht.scores,ht.num,ht.size,ht.base,ht.tiers⟩
  · simpa only [mem_dl hc] using ht.side.away
  simpa only [mem_dl hc] using ht.side.exits

end OP3440.Fans.Strong.Paired.Offset

open Finset in
theorem op3440_paired_endpoint_scores {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {w : V} (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (T U D E : Finset V) (hd : 2 ≤ k-D.card) (he : 2 ≤ k-E.card)
    (ht : ∀ v ∈ T, v ∉ C.support ∧ v ∉ D ∧ ∀ z, G.Adj v z → z ∈ T ∨ z ∈ C.support ∨ z ∈ D)
    (hu : ∀ v ∈ U, v ∉ C.support ∧ v ∉ E ∧ ∀ z, G.Adj v z → z ∈ U ∨ z ∈ C.support ∨ z ∈ E)
    (W Z : V → ℕ) (s h n t r m : ℕ)
    (hn : 2 ≤ n) (hn' : n ≤ T.card) (hs : s+2*h+2 ≤ 2*n)
    (hm : 2 ≤ m) (hm' : m ≤ U.card) (hs' : t+2*r+2 ≤ 2*m)
    (ha : ∀ i ∈ range h, n ≤ (T.filter fun v => i < W v).card)
    (hb : ∀ i ∈ range r, m ≤ (U.filter fun v => i < Z v).card)
    (hl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ T) ∧ s + W x + W y ≤ p.length)
    (hg : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ U) ∧ t + Z x + Z y ≤ p.length)
    (hc : ∀ x ∈ T, ∀ y ∈ U, ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∉ C.support) ∧
      s+h+W x + (t+r+Z y) + 2 ≤ p.length) :
    (s+2*h+2)*(k-D.card) + (t+2*r+2)*(k-E.card) ≤ C.length +
      2*(∑ i ∈ range h, min (k-D.card) (T \ T.filter (fun v => i < W v)).card) +
      2*(∑ i ∈ range r, min (k-E.card) (U \ U.filter (fun v => i < Z v)).card) := by
  have h1 := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hCmax
  have heq := SimpleGraph.Walk.length_dropLast_add_one hC.not_nil
  have hr := OP3440.edge_max (SimpleGraph.Walk.adj_penultimate hC.not_nil) heq (by omega) hCmax
  have hT : OP3440.Fans.Strong.Paired.Offset.Wing C T D W s h n :=
    ⟨⟨fun _ h => (ht _ h).1,fun _ h => (ht _ h).2.1,fun _ h => (ht _ h).2.2⟩,hl,hn,hn',hs,ha⟩
  have hU : OP3440.Fans.Strong.Paired.Offset.Wing C U E Z t r m :=
    ⟨⟨fun _ h => (hu _ h).1,fun _ h => (hu _ h).2.1,fun _ h => (hu _ h).2.2⟩,hg,hm,hm',hs',hb⟩
  have hsize := OP3440.Fans.Strong.Paired.Offset.joint (R := C.dropLast) hG
    ⟨hC.isPath_dropLast,hr⟩ (by omega) (fun x Q h => (hCmax x Q h).trans_eq heq.symm)
    (OP3440.Fans.Strong.Paired.Offset.opened hC hT) hd
    (OP3440.Fans.Strong.Paired.Offset.opened hC hU) he
    (by simpa only [OP3440.Fans.Strong.Paired.Offset.Cross,OP3440.mem_dl hC] using hc)
  rw [heq] at hsize
  exact hsize
