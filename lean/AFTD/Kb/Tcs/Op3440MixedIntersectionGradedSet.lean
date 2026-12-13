import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440TwoExteriorSetsCircumference
import AFTD.Kb.Tcs.Op3440MixedIntersectionExteriorSet
import AFTD.Kb.Tcs.Op3440MixedIntersectionOrder
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Rate

/-!
# op3440_mixed_intersection_graded_set

Topic: graphs   Node: 7c210fbeaf3a

Provenance: original. Related work: Original partial result for OP-3440, arXiv:2612.14683, Conjecture 1. Extends op3440_mixed_intersection_graded_exterior from a component to an arbitrary exterior set using the blocker labels of op3440_exterior_set_circumference. Compare the component method in arXiv:2606.03696.

In a finite simple k-connected graph with k ≥ 2, let P be a longest simple path and C a longest simple cycle. Let T be any set of vertices outside C. Let A ⊆ T have at least two vertices. Suppose 2 ≤ s ≤ |T| and 2|T ∖ A| ≤ s. Any two distinct vertices of T are joined inside T by a simple path of at least s−2 edges plus one edge for each endpoint in A. If every s+2 consecutive vertices of P include a vertex of C, then P and C share at least k vertices.
-/

namespace OP3440.Fans.Strong.Paired.Layer
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {s k n : ℕ}
  {T A B D X Y : Finset V}

def Lands (T D : Finset V) (R : G.Walk c d) (p : G.Walk a x) : Prop :=
  a ∈ T ∧ (∀ v ∈ p.support, v ∈ R.support → v = x) ∧ ∀ v ∈ p.support, v ∉ D

noncomputable def Gates (T D : Finset V) (R : G.Walk c d) : Finset V := by
  classical
  exact R.support.toFinset.filter fun x => ∃ (a : V) (p : G.Walk a x), Lands T D R p

lemma gate_iff : x ∈ Gates T D R ↔ x ∈ R.support ∧ ∃ (a : V) (p : G.Walk a x), Lands T D R p := by
  classical
  simp only [Gates,mem_filter,List.mem_toFinset]

def Stops (T D : Finset V) (R : G.Walk c d) (z x : V) : Prop :=
  ∀ ⦃a⦄ (p : G.Walk a x), Lands T D R p → z ∈ p.support

lemma Lands.simplify {p : G.Walk a x} (h : Lands T D R p) : Lands T D R p.bypass :=
  ⟨h.1,fun _ hh => h.2.1 _ (p.support_bypass_subset_support hh),
    fun _ hh => h.2.2 _ (p.support_bypass_subset_support hh)⟩

lemma stops_of_earlier (hxy : u ≠ v) (hu : Stops T D R u x)
    {l : G.Walk a u} {j : G.Walk u v} {r : G.Walk v x}
    (hp : ((l.append j).append r).IsPath) (he : Lands T D R ((l.append j).append r))
    (hy : Stops T D R v y) : Stops T D R u y := by
  intro b p h
  have hq := p.bypass_isPath
  have hq' := h.simplify
  obtain ⟨l',r',hr⟩ := mem_support_iff_exists_append.mp (hy _ hq')
  rw [hr] at hq hq'
  have hr' : ∀ w ∈ r.support, w ∈ R.support → w = x :=
    fun _ hw => he.2.1 _ (support_subset_support_append_right _ _ hw)
  have hnew : Lands T D R (l'.append r) := by
    refine ⟨hq'.1,?_,?_⟩
    rotate_left
    ·
      intro w hw
      rcases (mem_support_append_iff ..).mp hw with h1|h1
      · exact hq'.2.2 _ (support_subset_support_append_left _ _ h1)
      exact he.2.2 _ (support_subset_support_append_right _ _ h1)
    intro w hw hc
    rcases (mem_support_append_iff ..).mp hw with h1|h1
    · have h2 := hq'.2.1 _ (support_subset_support_append_left _ _ h1) hc
      have h3 : w = v := by
        by_contra hn
        exact hq.ne_of_mem_support_of_append hn h1 (h2.symm ▸ r'.end_mem_support) rfl
      exact hr' _ (h3.symm ▸ r.start_mem_support) hc
    exact hr' _ h1 hc
  have hur : u ∉ r.support := fun h => hp.ne_of_mem_support_of_append hxy
    (support_subset_support_append_left _ _ l.end_mem_support) h rfl
  have hul := ((mem_support_append_iff ..).mp (hu _ hnew)).resolve_right hur
  apply p.support_bypass_subset_support
  rw [hr]
  exact support_subset_support_append_left _ _ hul

noncomputable def Shadow (T D : Finset V) (R : G.Walk c d) (u : V) : Finset V := by
  classical
  exact (Gates T D R).filter (Stops T D R u)

lemma shadow_iff : x ∈ Shadow T D R u ↔ x ∈ Gates T D R ∧ Stops T D R u x := by
  classical
  exact mem_filter

lemma nested (hu : x ∈ Shadow T D R u) (hv : x ∈ Shadow T D R v) :
    Shadow T D R u ⊆ Shadow T D R v ∨ Shadow T D R v ⊆ Shadow T D R u := by
  by_cases hn : u = v
  · exact .inl (by rw [hn])
  obtain ⟨_,a,p,hp⟩ := gate_iff.mp (shadow_iff.mp hu).1
  have he := hp.simplify
  have h := p.bypass_isPath
  have h1 := (shadow_iff.mp hu).2
  have h2 := (shadow_iff.mp hv).2
  rcases order_paths (h1 _ he) (h2 _ he) with ⟨l,j,r,e⟩|⟨l,j,r,e⟩
  · rw [e] at he h
    exact .inr fun y hy => shadow_iff.mpr ⟨(shadow_iff.mp hy).1,
      stops_of_earlier hn h1 h he (shadow_iff.mp hy).2⟩
  rw [e] at he h
  exact .inl fun y hy => shadow_iff.mpr ⟨(shadow_iff.mp hy).1,
    stops_of_earlier (Ne.symm hn) h2 h he (shadow_iff.mp hy).2⟩

lemma labels [Fintype V] (T D : Finset V) (R : G.Walk c d) :
    ∃ f : V → V, (∀ x ∈ Gates T D R, Stops T D R (f x) x) ∧
      ∀ x ∈ Gates T D R, ∀ y ∈ Gates T D R, ∀ z, Stops T D R z x → Stops T D R z y → f x = f y := by
  classical
  let S := Shadow T D R
  have hex (x : V) : ∃ u, Stops T D R u x ∧ ∀ v, Stops T D R v x → (S v).card ≤ (S u).card := by
    let F := univ.filter (fun u => Stops T D R u x)
    have hx : x ∈ F := mem_filter.mpr ⟨mem_univ _,fun _ p _ => p.end_mem_support⟩
    obtain ⟨u,hu,hm⟩ := exists_max_image F (fun v => (S v).card) ⟨_,hx⟩
    exact ⟨u,(mem_filter.mp hu).2,fun v hv => hm _ (mem_filter.mpr ⟨mem_univ _,hv⟩)⟩
  choose g hg hm using hex
  have hin (x : V) (hx : x ∈ Gates T D R) (z : V) (hz : Stops T D R z x) : S z ⊆ S (g x) := by
    rcases nested (shadow_iff.mpr ⟨hx,hz⟩) (shadow_iff.mpr ⟨hx,hg x⟩) with h|h
    · exact h
    exact (eq_of_subset_of_card_le h (hm _ _ hz)).symm.subset
  let rep := fun W : Finset V => if h : ∃ v, S v = W then Classical.choose h else c
  have hrep (x : V) : S (rep (S x)) = S x := by
    have h : ∃ v, S v = S x := ⟨x,rfl⟩
    simp only [rep,dif_pos h]
    exact Classical.choose_spec h
  refine ⟨fun x => rep (S (g x)),?_,?_⟩
  · intro x hx
    have h : x ∈ S (rep (S (g x))) := by rw [hrep]; exact shadow_iff.mpr ⟨hx,hg _⟩
    exact (shadow_iff.mp h).2
  intro x hx y hy z hz hz'
  have h1 : y ∈ S (g x) := hin _ hx _ hz (shadow_iff.mpr ⟨hy,hz'⟩)
  have h2 : x ∈ S (g y) := hin _ hy _ hz' (shadow_iff.mpr ⟨hx,hz⟩)
  exact congrArg rep (Subset.antisymm (hin y hy _ (shadow_iff.mp h1).2)
    (hin x hx _ (shadow_iff.mp h2).2))

variable [Fintype V]

lemma cover (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (htd : ∀ v ∈ T, v ∉ D) {B : Finset V} (hd : B.card < k-D.card)
    (h : ∀ x ∈ Gates T D R, ∀ ⦃a : V⦄ (p : G.Walk a x), Lands T D R p → ∃ w ∈ p.support, w ∈ B) :
    T ⊆ B := by
  have h1 := card_union_le B D
  have h2 : (B ∪ D).card < k := by omega
  have h3 : T ⊆ B ∪ D := by
    apply Strong.covers hG hr hk h2
    intro x hx a p hp
    by_cases hv : ∀ v ∈ p.support, v ∉ D
    · have hl : Lands T D R p := ⟨hp.1,hp.2,hv⟩
      obtain ⟨w,hw,hw'⟩ := h x (gate_iff.mpr ⟨(Strong.gate_iff.mp hx).1,a,p,hl⟩) p hl
      exact ⟨w,hw,mem_union_left _ hw'⟩
    push Not at hv
    obtain ⟨w,hw,hw'⟩ := hv
    exact ⟨w,hw,mem_union_right _ hw'⟩
  exact fun v hv => (mem_union.mp (h3 hv)).resolve_right (htd v hv)

lemma surplus (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (htd : ∀ v ∈ T, v ∉ D) (ht : ∀ v ∈ T, v ∉ R.support) {f : V → V}
    (hf : ∀ x ∈ Gates T D R, Stops T D R (f x) x)
    (hb : ((Gates T D R).image f).card < k-D.card) :
    ((Gates T D R).image f).card + T.card*(k-D.card-((Gates T D R).image f).card) ≤ (Gates T D R).card := by
  classical
  let A := Gates T D R
  let B := A.image f
  have htb : T ⊆ B := by
    apply cover hG hr hk htd hb
    intro x hx a p hp
    exact ⟨f x,hf _ hx _ hp,mem_image_of_mem _ hx⟩
  let F := fun v => A.filter (fun x => f x = v)
  have hbig : ∀ v ∈ B, 1 + (if v ∈ T then k-D.card-B.card else 0) ≤ (F v).card := by
    intro v hv
    by_cases h : v ∈ T
    · let J := (B.erase v) ∪ F v
      have hd : k-D.card ≤ J.card := by
        by_contra! hlt
        have h1 : T ⊆ J := by
          apply cover hG hr hk htd hlt
          intro x hx a p hp
          by_cases e : f x = v
          · exact ⟨x,p.end_mem_support,mem_union_right _ (mem_filter.mpr ⟨hx,e⟩)⟩
          exact ⟨f x,hf _ hx _ hp,mem_union_left _
            (mem_erase.mpr ⟨e,mem_image_of_mem _ hx⟩)⟩
        have h2 := (mem_union.mp (h1 h)).resolve_left (notMem_erase _ _)
        exact ht _ h (gate_iff.mp (mem_filter.mp h2).1).1
      rw [if_pos h]
      have h1 := hd.trans (card_union_le _ _)
      have h2 := card_erase_add_one hv
      change B.card < k-D.card at hb
      omega
    rw [if_neg h,add_zero]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have h1 := sum_le_sum (s := B) hbig
  have h2 : ∑ v ∈ B, (F v).card = A.card := by
    unfold F
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr]
    exact fun _ hx => mem_image_of_mem _ hx
  have h3 : B.filter (fun v => v ∈ T) = T := by
    ext v
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨htb h,h⟩⟩
  rw [h2,sum_add_distrib,← sum_filter,h3,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at h1
  exact h1

lemma price (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (htd : ∀ v ∈ T, v ∉ D) (haw : ∀ v ∈ T, v ∉ R.support) (hs : 2 ≤ s) (ht : s ≤ T.card)
    (hX : ∀ x ∈ X, x ∈ R.support) (hTX : Gates T D R ⊆ X) (hn : 2 ≤ X.card)
    (hsx : s = 2 ∨ 2 ≤ k-D.card)
    {f j : V → V} (hf : ∀ x ∈ Gates T D R, Stops T D R (f x) x)
    (hj : ∀ x ∈ X, j x ∈ X ∧ ∀ y ∈ X, span R x (j x) ≤ span R x y) :
    s*(k-D.card) ≤ (Gates T D R).card + (switches X (Gates T D R) f j).card*(s-1) := by
  let Y := Gates T D R
  let b := (Y.image f).card
  have hby : b ≤ Y.card := card_image_le
  by_cases hh : ∀ x ∈ Y, ∃ z ∈ X, z ∉ Y ∨ f x ≠ f z
  · have hc := Nat.mul_le_mul_right (s-1) (switch_count hX f j hTX hj hh)
    change b*(s-1) ≤ _ at hc
    have hs' : s = (s-1)+1 := by omega
    by_cases hb : k-D.card ≤ b
    · have h1 := Nat.mul_le_mul_left s hb
      have h2 : s*b = b*(s-1)+b := by nlinarith only [congrArg (b * ·) hs']
      change s*(k-D.card) ≤ Y.card + _
      omega
    have h1 := surplus hG hr hk htd haw hf (lt_of_not_ge hb)
    have h2 := Nat.mul_le_mul_right (k-D.card-b) ht
    change b + T.card * (k-D.card-b) ≤ Y.card at h1
    change s*(k-D.card) ≤ Y.card + _
    have he : k-D.card-b+b = k-D.card := by omega
    nlinarith only [h1,h2,hc,congrArg (s * ·) he,congrArg (b * ·) hs']
  push Not at hh
  obtain ⟨x,hx,he⟩ := hh
  have hsub : Y.image f ⊆ {f x} := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact mem_singleton.mpr (he y (hTX hy)).2.symm
  have hb : b ≤ 1 := (card_le_card hsub).trans_eq (card_singleton _)
  have heq : Y = X := Subset.antisymm hTX (fun z hz => (he z hz).1)
  have h1 : k-D.card ≤ b := by
    by_contra! hn'
    have h2 := card_le_card (cover hG hr hk htd hn' (fun x hx _ p hp => ⟨f x,hf _ hx _ hp,mem_image_of_mem _ hx⟩))
    exact (show ¬ T.card ≤ b by omega) h2
  have hs' : s = 2 := hsx.resolve_right (by omega)
  have h3 : 2 ≤ Y.card := by rw [heq]; exact hn
  change s*(k-D.card) ≤ Y.card + _
  rw [hs']
  omega


lemma trim {p : G.Walk a x} (hp : Lands T D R p) (hB : ∀ v ∈ B, v ∉ T → v ∈ D) :
    ∃ u ∈ T, ∃ q : G.Walk u x, q.support ⊆ p.support ∧
      (∀ w ∈ q.support, w = u ∨ w = x ∨ w ∈ Free B R) := by
  obtain ⟨u,hu,q,l,he,hq⟩ := prefix_hit (p := p.reverse) (T : Set V)
    ⟨_,p.reverse.end_mem_support,hp.1⟩
  have hsub : q.support ⊆ p.support := by
    intro v hv
    rw [← List.mem_reverse,← support_reverse,he]
    exact support_subset_support_append_left _ _ hv
  refine ⟨u,hu,q.reverse,fun _ h => hsub (by simpa using h),?_⟩
  intro w hw
  rw [support_reverse,List.mem_reverse] at hw
  by_cases ht : w ∈ T
  · exact .inl (hq _ hw ht)
  by_cases hh : w ∈ R.support
  · exact .inr (.inl (hp.2.1 _ (hsub hw) hh))
  have hnb : w ∉ B := fun hb => hp.2.2 _ (hsub hw) (hB _ hb ht)
  exact .inr (.inr (mem_filter.mpr ⟨mem_univ _,hnb,hh⟩))

lemma two_legs (hB : ∀ v ∈ B, v ∉ T → v ∈ D)
    (hn : ∀ z, Stops T D R z x → Stops T D R z y → False) :
    ∃ a ∈ T, ∃ b ∈ T, ∃ p : G.Walk a x, ∃ q : G.Walk b y, p.IsPath ∧ q.IsPath ∧
      (∀ w ∈ p.support, w = a ∨ w = x ∨ w ∈ Free B R) ∧
      (∀ w ∈ q.support, w = b ∨ w = y ∨ w ∈ Free B R) ∧ p.support.Disjoint q.support := by
  let : Nonempty V := ⟨x⟩
  have h : ∀ z, ∃ a ∈ (T : Set V), ∃ b ∈ ({x,y} : Set V), ∃ p : G.Walk a b,
      (∀ w ∈ p.support, w = a ∨ w = b ∨ w ∈ Free B R) ∧ z ∉ p.support := by
    intro z
    by_cases h : Stops T D R z x
    · have h' : ¬Stops T D R z y := hn z h
      unfold Stops at h'
      push Not at h'
      obtain ⟨a,p,hp,hz⟩ := h'
      obtain ⟨u,hu,q,hsub,hq⟩ := trim hp hB
      exact ⟨u,hu,y,by simp,q,hq,fun h => hz (hsub h)⟩
    unfold Stops at h
    push Not at h
    obtain ⟨a,p,hp,hz⟩ := h
    obtain ⟨u,hu,q,hsub,hq⟩ := trim hp hB
    exact ⟨u,hu,x,by simp,q,hq,fun h => hz (hsub h)⟩
  obtain ⟨a,ha,u,hu,b,hb,v,hv,p,q,hp,hq,hi,hj,hd⟩ := two_disjoint_paths_of_avoids_one G _ _ _ h
  have hne : u ≠ v := fun e => hd p.end_mem_support (e.symm ▸ q.end_mem_support)
  rcases pair_order hu hv hne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨a,ha,b,hb,p,q,hp,hq,hi,hj,hd⟩
  exact ⟨b,hb,a,ha,q,p,hq,hp,hj,hi,hd.symm⟩

lemma bridge (ht : ∀ v ∈ T, v ∉ R.support) (hl : Graded G T A s)
    (ha : a ∈ T) (hb : b ∈ T) (hx : x ∈ R.support) (hy : y ∈ R.support)
    {p : G.Walk a x} {q : G.Walk b y}
    (hp : p.IsPath) (hq : q.IsPath)
    (hi : ∀ v ∈ p.support, v = a ∨ v = x ∨ v ∈ Free T R)
    (hj : ∀ v ∈ q.support, v = b ∨ v = y ∨ v ∈ Free T R)
    (hd : p.support.Disjoint q.support) : Jump R x y (s-2 + gain A a + gain A b + (p.length-1) + (q.length-1)) := by
  have hn : a ≠ b := fun e => hd p.start_mem_support (e.symm ▸ q.start_mem_support)
  obtain ⟨r,hr,hw,hL⟩ := hl _ ha _ hb hn
  have hpp (v) (hv : v ∈ p.support) (h : v ∈ T) : v = a :=
    (hi _ hv).resolve_right (fun e => e.elim (fun e => ht v h (e.symm ▸ hx))
      (fun h' => (mem_filter.mp h').2.1 h))
  have hqq (v) (hv : v ∈ q.support) (h : v ∈ T) : v = b :=
    (hj _ hv).resolve_right (fun e => e.elim (fun e => ht v h (e.symm ▸ hy))
      (fun h' => (mem_filter.mp h').2.1 h))
  have h1 := join hp.reverse hr (fun v hv h => hpp _ (by simpa using hv) (hw _ h))
  refine ⟨(p.reverse.append r).append q,?_,?_,?_⟩
  · apply join h1 hq
    intro v hv h
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    exact hqq _ h (hw _ (hv.resolve_left (fun h' => hd h' h)))
  · have h2 : p.length ≠ 0 := fun he => ht a ha ((eq_of_length_eq_zero (p := p) he).symm ▸ hx)
    have h3 : q.length ≠ 0 := fun he => ht b hb ((eq_of_length_eq_zero (p := q) he).symm ▸ hy)
    rw [length_append,length_append,length_reverse]
    omega
  intro v hv h
  rw [mem_support_append_iff,mem_support_append_iff,support_reverse,List.mem_reverse] at hv
  rcases hv with (hv|hv)|hv
  · exact .inl (((hi _ hv).resolve_left (fun e => ht _ ha (e ▸ h))).resolve_right
      (fun h' => (mem_filter.mp h').2.2 h))
  · exact (ht _ (hw _ hv) h).elim
  exact .inr (((hj _ hv).resolve_left (fun e => ht _ hb (e ▸ h))).resolve_right
    (fun h' => (mem_filter.mp h').2.2 h))


lemma one_high (ht : ∀ v ∈ T, v ∉ R.support) (hl : Graded G T A s)
    (hs : 2 ≤ s) (ha : A ⊆ T) (hn : x ≠ y)
    (hx : x ∈ Gates A (T \ A) R) (hy : y ∈ R.support)
    (hf : ∀ z, Stops T ∅ R z x → Stops T ∅ R z y → False) :
    Jump R x y (s-1) := by
  obtain ⟨u,hu,v,hv,p,q,hp,hq,hi,hj,hd⟩ := two_legs (B := T) (fun _ h h' => (h' h).elim) hf
  obtain ⟨hx,a,r,hr⟩ := gate_iff.mp hx
  obtain ⟨l,hl',hL,hW⟩ := bridge ht hl hu hv hx hy hp hq hi hj hd
  by_cases hh : s-1+2 ≤ l.length
  · exact ⟨l,hl',hh,hW⟩
  have hq1 : q.length ≤ 1 := by omega
  have hv' : v ∉ A := by
    intro h
    rw [show gain A v = 1 by simp [gain,h]] at hL
    omega
  obtain ⟨b,hb,t,-,ht'⟩ := trim hr (B := T) (fun _ h h' => mem_sdiff.mpr ⟨h,h'⟩)
  have hsupp : ∀ w ∈ t.bypass.support, w = b ∨ w = x ∨ w ∈ Free T R :=
    fun _ hw => ht' _ (t.support_bypass_subset_support hw)
  have hqn : q.length ≠ 0 := fun h => ht v hv ((eq_of_length_eq_zero (p := q) h).symm ▸ hy)
  have hd' : t.bypass.support.Disjoint q.support := by
    intro w hw hw'
    have e := adj_of_length_eq_one (p := q) (by omega)
    rw [eq_of_length_le_one (q := e.toWalk) hq1 (by simp)] at hw'
    have hwy : w = v ∨ w = y := by simpa using hw'
    rcases hsupp _ hw with h|h|h
    · subst w
      rcases hwy with h|h
      · exact hv' (h ▸ hb)
      exact ht b (ha hb) (h.symm ▸ hy)
    · subst w
      exact hn (hwy.resolve_left (fun h => ht _ hv (h ▸ hx)))
    · exact hwy.elim (fun e => (mem_filter.mp h).2.1 (e.symm ▸ hv))
        (fun e => (mem_filter.mp h).2.2 (e.symm ▸ hy))
  obtain ⟨m,hm,hm',hm''⟩ := bridge ht hl (ha hb) hv hx hy t.bypass_isPath hq hsupp hj hd'
  rw [show gain A b = 1 by simp [gain,hb]] at hm'
  exact ⟨m,hm,by omega,hm''⟩

omit [Fintype V] in
lemma to_gate (hx : x ∈ Gates T D R) : x ∈ Strong.Gates T R := by
  obtain ⟨hx,a,p,hp⟩ := gate_iff.mp hx
  exact Strong.gate_iff.mpr ⟨hx,a,p,hp.1,hp.2.1⟩

lemma pay (hr : Long R)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (ht : ∀ v ∈ T, v ∉ R.support) (hl : Graded G T A s) (hs : 2 ≤ s)
    (ha : A ⊆ T) {f g j : V → V}
    (hx : x ∈ Gates T ∅ R) (hy : j x ∈ Gates T ∅ R) (hn : x ≠ j x)
    (hf : ∀ z, Stops T ∅ R z x → Stops T ∅ R z (j x) → f x = f (j x))
    (hg : x ∈ Gates A (T \ A) R → j x ∈ Gates A (T \ A) R →
      ∀ z, Stops A (T \ A) R z x → Stops A (T \ A) R z (j x) → g x = g (j x)) :
    rate (Gates T ∅ R) (Gates A (T \ A) R) s f g j x ≤ span R x (j x) := by
  have hL : Linked G T 0 := by
    intro u hu v hv he
    obtain ⟨p,hp,hw,-⟩ := hl _ hu _ hv he
    exact ⟨p,hp,hw,Nat.zero_le _⟩
  have hu := (gate_iff.mp hx).1
  have hv := (gate_iff.mp hy).1
  have h2 := span_jump hr hm hu hv hn (short_jump ht hL (to_gate hx) (to_gate hy) hn)
  have hb : x ∈ switches (Gates T ∅ R) (Gates T ∅ R) f j ↔ f x ≠ f (j x) := by
    simp [switches,hx,hy]
  have hc : x ∈ switches (Gates T ∅ R) (Gates A (T \ A) R) g j ↔
      x ∈ Gates A (T \ A) R ∧ (j x ∉ Gates A (T \ A) R ∨ g x ≠ g (j x)) := mem_filter
  unfold rate gain
  simp only [hb,hc]
  apply effort_le hs h2
  · intro h
    obtain ⟨u,hu',v,hv',p,q,hp,hq,hi,hj,hd⟩ :=
      two_legs (T := T) (B := T) (fun _ h h' => (h' h).elim) (fun z a b => h (hf z a b))
    have := span_jump hr hm hu hv hn (bridge ht hl hu' hv' hu hv hp hq hi hj hd)
    omega
  · intro h h'
    have hJ : Jump R x (j x) (s-1) := by
      rcases h' with h'|h'
      · exact one_high ht hl hs ha hn h' hv (fun z a b => h (hf z a b))
      exact (one_high ht hl hs ha hn.symm h' hu (fun z a b => h (hf z b a))).rev
    have := span_jump hr hm hu hv hn hJ
    omega
  intro h1 h3 h4
  obtain ⟨u,hu',v,hv',p,q,hp,hq,hi,hj,hd⟩ :=
    two_legs (T := A) (B := T) (D := T \ A) (fun _ h h' => mem_sdiff.mpr ⟨h,h'⟩)
      (fun z a b => h4 (hg h1 h3 z a b))
  have h := span_jump hr hm hu hv hn (bridge ht hl (ha hu') (ha hv') hu hv hp hq hi hj hd)
  simp only [gain,if_pos hu',if_pos hv'] at h
  omega

lemma variable_size (hG : simple_graph_is_k_connected G k) (hr : Long R) (hk : k ≤ R.length+1)
    (hk' : 2 ≤ k)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (ht : ∀ v ∈ T, v ∉ R.support) (hl : Graded G T A s) (hs : 2 ≤ s) (hs' : s ≤ T.card)
    (ha : A ⊆ T) (ha' : 2 ≤ A.card) :
    s*k + 2*(k-(T \ A).card) ≤ R.length+1 := by
  let X := Gates T ∅ R
  let Y := Gates A (T \ A) R
  have hX : ∀ x ∈ X, x ∈ R.support := fun _ hx => (gate_iff.mp hx).1
  have hY : Y ⊆ X := by
    intro x hx
    obtain ⟨hx,v,p,hp⟩ := gate_iff.mp hx
    exact gate_iff.mpr ⟨hx,v,p,ha hp.1,hp.2.1,fun w _ => notMem_empty _⟩
  obtain ⟨f,hf,hf'⟩ := labels T ∅ R
  obtain ⟨g,hg,hg'⟩ := labels A (T \ A) R
  have hn : 2 ≤ X.card := by
    have hi : Strong.Gates T R ⊆ X := by
      intro x hx
      obtain ⟨hx,v,p,hp⟩ := Strong.gate_iff.mp hx
      exact gate_iff.mpr ⟨hx,v,p,hp.1,hp.2,fun w _ => notMem_empty _⟩
    exact hk'.trans ((gate_size hG hr.1 hk ht (card_pos.mp (by omega))).trans (card_le_card hi))
  obtain ⟨j,hj,he,hi⟩ := next_map hX hn
  have h1 := price hG hr.1 hk (D := ∅) (fun w _ => notMem_empty _) ht hs hs' hX
    (Subset.refl _) hn (.inr (by simpa using hk')) hf hj
  have h2 := price hG hr.1 hk (T := A) (D := T \ A) (s := 2)
    (fun _ h h' => (mem_sdiff.mp h').2 h) (fun _ h => ht _ (ha h))
    le_rfl ha' hX hY hn (.inl rfl) hg hj
  simp only [card_empty,Nat.sub_zero] at h1
  simp only [Nat.reduceSub,mul_one] at h2
  have h3 := span_count hX (rate X Y s f g j) (fun x hx y hy =>
    (pay (j := j) (f := f) (g := g) hr hm ht hl hs ha hx (hj x hx).1 (he x hx)
      (hf' x hx _ (hj x hx).1) (fun hx' hy' => hg' x hx' _ hy')).trans
      ((hj x hx).2 y hy))
  rw [rate_sum X Y s f g j (fun _ hx => (hj _ hx).1) hi hY] at h3
  exact (Nat.add_le_add h1 h2).trans ((Nat.add_assoc _ _ _).ge.trans h3)

lemma rise (hG : simple_graph_is_k_connected G k) (hc : C.IsCycle) (hs : 2 ≤ s)
    (hk : 2 ≤ k) (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ C.length)
    (ht : ∀ v ∈ T, v ∉ C.support) (ha : A ⊆ T) (ha' : 2 ≤ A.card) (hs' : s ≤ T.card)
    (hl : Graded G T A s) (h : Detour P) :
    s*k + 2*(k-(T \ A).card) + s ≤ P.length+1 := by
  have h1 := op3440_k_connected_longest_cycle_length_gt G k hk hG C hc hm
  have he := length_dropLast_add_one hc.not_nil
  have hr := edge_max (adj_penultimate hc.not_nil) he (by omega) hm
  have ht' : ∀ v ∈ T, v ∉ C.dropLast.support := by simpa only [mem_dl hc] using ht
  have hsize := variable_size (R := C.dropLast) hG ⟨hc.isPath_dropLast,hr⟩ (by omega) hk
    (fun x Q h => (hm x Q h).trans_eq he.symm) ht' hl hs hs' ha ha'
  have hh := gate_size hG hc.isPath_dropLast (by omega) ht' (card_pos.mp (by omega))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Strong.Gates T C.dropLast).card by omega)
  obtain ⟨hx,a,r,hp⟩ := Strong.gate_iff.mp hx
  have hR : Lands T ∅ C.dropLast r := ⟨hp.1,hp.2,fun w _ => notMem_empty _⟩
  obtain ⟨v,hv,t,-,htv⟩ := trim hR (B := T) (fun _ h h' => (h' h).elim)
  obtain ⟨u,hu,hn⟩ : ∃ u ∈ A, u ≠ v := by
    by_contra! hf
    have hsub : A ⊆ {v} := fun _ h => mem_singleton.mpr (hf _ h)
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  obtain ⟨p,hp,hp',hL⟩ := hl u (ha hu) v hv hn
  rw [show gain A u = 1 by simp [gain,hu]] at hL
  have hx' := (mem_dl hc _).mp hx
  let Q := C.rotate x hx'
  have hq : Q.IsCycle := hc.rotate hx'
  have hQ : ∀ w ∈ Q.dropLast.support, w ∈ C.support := fun w hw =>
    (mem_support_rotate_iff _ _ _).mp ((mem_dl hq _).mp hw)
  have hi : ∀ z ∈ t.bypass.support, z = v ∨ z = x ∨ z ∈ Free T C.dropLast :=
    fun z hz => htv _ (t.support_bypass_subset_support hz)
  have hlen : t.bypass.length ≠ 0 := fun h => ht' v hv ((eq_of_length_eq_zero (p := t.bypass) h).symm ▸ hx)
  have hpt := join hp t.bypass_isPath (by
    intro z hz hz'
    exact (hi z hz').resolve_right (fun h => h.elim
      (fun e => ht' _ (hp' _ hz) (e.symm ▸ hx)) (fun h' => (mem_filter.mp h').2.1 (hp' _ hz))))
  have hpq := join hpt hq.isPath_dropLast (by
    intro z hz hz'
    have hzC := hQ _ hz'
    rw [mem_support_append_iff] at hz
    have ht0 := hz.resolve_left (fun h => ht _ (hp' _ h) hzC)
    exact ((hi _ ht0).resolve_left (fun h => ht _ hv (h ▸ hzC))).resolve_right
      (fun h' => (mem_filter.mp h').2.2 ((mem_dl hc _).mpr hzC)))
  have hle := h.2 _ _ _ hpq
  rw [length_append,length_append] at hle
  have hqL := length_dropLast_add_one hq.not_nil
  have hlen' : Q.length = C.length := length_rotate C x hx'
  omega
end OP3440.Fans.Strong.Paired.Layer

theorem op3440_mixed_intersection_graded_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (T A : Finset V) (ht : ∀ v ∈ T, v ∉ C.support)
    (s : ℕ) (hs : 2 ≤ s) (hs' : s ≤ T.card) (ha : A ⊆ T) (ha' : 2 ≤ A.card)
    (hb : 2*(T \ A).card ≤ s)
    (hl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ T) ∧
        s-2 + (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) ≤ p.length)
    (hgap : ∀ i : ℕ, i+(s+1) ≤ P.length →
      ∃ j : ℕ, i ≤ j ∧ j ≤ i+(s+1) ∧ P.getVert j ∈ C.support) :
    k ≤ {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
  classical
  by_contra! hn
  let S : Finset V := P.support.toFinset ∩ C.support.toFinset
  have hS : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have heq : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [hS]
  rw [heq] at hn
  have h1 := OP3440.Fans.Strong.Paired.Layer.rise (P := P) hG hC hs hk hCmax ht ha ha' hs' hl ⟨hP,hPmax⟩
  have h2 : k*(s+2) ≤ P.length+1 := by rw [Nat.mul_add,Nat.mul_comm k s]; omega
  have h3 : (S.card+1)*(s+1+1) ≤ P.length+1 := (Nat.mul_le_mul_right (s+2) hn).trans h2
  obtain ⟨i,hi,h⟩ := OP3440.Fans.Strong.blank_indices hP h3
  obtain ⟨j,hj,hj',hjc⟩ := hgap i hi
  exact h j hj hj' ((hS _).mpr ⟨P.getVert_mem_support j,hjc⟩)
