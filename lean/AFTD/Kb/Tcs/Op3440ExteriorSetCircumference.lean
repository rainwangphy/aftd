import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionOrder
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# op3440_exterior_set_circumference

Topic: graphs   Node: 4b617ef44281

Provenance: original. Related work: Original partial result for OP-3440, arXiv:2612.14683, Conjecture 1. Compare the strong attachments of components in arXiv:2606.03696, Lemmas 3.2 and 3.3. Here the specified exterior set need not be a component. Uses the two-path packing lemma two_disjoint_paths_of_avoids_one and the cyclic spacing argument of op3440_external_path_circumference.

Let G be a finite simple k-connected graph with k ≥ 2, and C a longest simple cycle over all choices of basepoint. Let s be a nonnegative integer, and T a set of at least s+1 vertices of G, all outside C. Suppose that for every two distinct vertices of T there is a simple path between them, entirely in T, of length at least s edges. Then C has length at least k(s+2) edges.
-/

namespace OP3440.Fans.Strong
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {m n k s : ℕ} {T A B : Finset V}

def Lands (T : Finset V) (R : G.Walk c d) (p : G.Walk a x) : Prop :=
  a ∈ T ∧ ∀ v ∈ p.support, v ∈ R.support → v = x

noncomputable def Gates (T : Finset V) (R : G.Walk c d) : Finset V := by
  classical
  exact R.support.toFinset.filter fun x => ∃ (a : V) (p : G.Walk a x), Lands T R p

lemma gate_iff : x ∈ Gates T R ↔ x ∈ R.support ∧ ∃ (a : V) (p : G.Walk a x), Lands T R p := by
  classical
  simp only [Gates,mem_filter,List.mem_toFinset]

def Stops (T : Finset V) (R : G.Walk c d) (z x : V) : Prop :=
  ∀ ⦃a⦄ (p : G.Walk a x), Lands T R p → z ∈ p.support

lemma Lands.simplify {p : G.Walk a x} (h : Lands T R p) : Lands T R p.bypass :=
  ⟨h.1,fun _ hh => h.2 _ (p.support_bypass_subset_support hh)⟩

lemma stops_of_earlier (hxy : u ≠ v) (hu : Stops T R u x)
    {l : G.Walk a u} {j : G.Walk u v} {r : G.Walk v x}
    (hp : ((l.append j).append r).IsPath) (he : Lands T R ((l.append j).append r))
    (hy : Stops T R v y) : Stops T R u y := by
  intro b p h
  have hq := p.bypass_isPath
  have hq' := h.simplify
  obtain ⟨l',r',hr⟩ := mem_support_iff_exists_append.mp (hy _ hq')
  rw [hr] at hq hq'
  have hr' : ∀ w ∈ r.support, w ∈ R.support → w = x :=
    fun _ hw => he.2 _ (support_subset_support_append_right _ _ hw)
  have hnew : Lands T R (l'.append r) := by
    refine ⟨hq'.1,?_⟩
    intro w hw hc
    rcases (mem_support_append_iff ..).mp hw with h1|h1
    · have h2 := hq'.2 _ (support_subset_support_append_left _ _ h1) hc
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

noncomputable def Shadow (T : Finset V) (R : G.Walk c d) (u : V) : Finset V := by
  classical
  exact (Gates T R).filter (Stops T R u)

lemma shadow_iff : x ∈ Shadow T R u ↔ x ∈ Gates T R ∧ Stops T R u x := by
  classical
  exact mem_filter

lemma nested (hu : x ∈ Shadow T R u) (hv : x ∈ Shadow T R v) :
    Shadow T R u ⊆ Shadow T R v ∨ Shadow T R v ⊆ Shadow T R u := by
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

lemma labels [Fintype V] (T : Finset V) (R : G.Walk c d) :
    ∃ f : V → V, (∀ x ∈ Gates T R, Stops T R (f x) x) ∧
      ∀ x ∈ Gates T R, ∀ y ∈ Gates T R, ∀ z, Stops T R z x → Stops T R z y → f x = f y := by
  classical
  let S := Shadow T R
  have hex (x : V) : ∃ u, Stops T R u x ∧ ∀ v, Stops T R v x → (S v).card ≤ (S u).card := by
    let F := univ.filter (fun u => Stops T R u x)
    have hx : x ∈ F := mem_filter.mpr ⟨mem_univ _,fun _ p _ => p.end_mem_support⟩
    obtain ⟨u,hu,hm⟩ := exists_max_image F (fun v => (S v).card) ⟨_,hx⟩
    exact ⟨u,(mem_filter.mp hu).2,fun v hv => hm _ (mem_filter.mpr ⟨mem_univ _,hv⟩)⟩
  choose g hg hm using hex
  have hin (x : V) (hx : x ∈ Gates T R) (z : V) (hz : Stops T R z x) : S z ⊆ S (g x) := by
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

end OP3440.Fans.Strong

namespace OP3440.Fans.Strong
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {m n k s : ℕ} {T A B : Finset V}

def Linked (G : SimpleGraph V) (T : Finset V) (s : ℕ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
    ∃ p : G.Walk a b, p.IsPath ∧ (∀ v ∈ p.support, v ∈ T) ∧ s ≤ p.length

lemma gate_leg (ht : ∀ v ∈ T, v ∉ R.support) (hx : x ∈ Gates T R) :
    ∃ a ∈ T, ∃ u, G.Adj x u ∧ ∃ q : G.Walk u a, ∀ v ∈ q.support, v ∉ R.support := by
  obtain ⟨hx,a,p,hp⟩ := gate_iff.mp hx
  have hn : x ≠ a := fun h => ht a hp.1 (h ▸ hx)
  obtain ⟨u,e,q,he⟩ := exists_eq_cons_of_ne hn p.bypass.reverse
  have hq := p.bypass_isPath.reverse
  rw [he] at hq
  refine ⟨a,hp.1,u,e,q,?_⟩
  intro v hv hh
  have h1 : v ∈ p.bypass.reverse.support := by rw [he]; exact List.mem_cons_of_mem _ hv
  exact ((cons_isPath_iff ..).mp hq).2 ((hp.simplify.2 _ (by simpa using h1) hh) ▸ hv)

lemma short_jump (ht : ∀ v ∈ T, v ∉ R.support) (hl : Linked G T s)
    (hx : x ∈ Gates T R) (hy : y ∈ Gates T R) (hn : x ≠ y) : Jump R x y 0 := by
  obtain ⟨a,ha,u,ex,p,hp⟩ := gate_leg ht hx
  obtain ⟨b,hb,v,ey,q,hq⟩ := gate_leg ht hy
  have h : ∃ j : G.Walk a b, ∀ w ∈ j.support, w ∈ T := by
    by_cases he : a = b
    · subst b
      exact ⟨.nil,by simpa using ha⟩
    obtain ⟨j,_,h,_⟩ := hl _ ha _ hb he
    exact ⟨j,h⟩
  obtain ⟨j,hj⟩ := h
  let l := (p.append j).append q.reverse
  have ho : ∀ w ∈ l.bypass.support, w ∉ R.support := by
    intro w hw
    have hh := l.support_bypass_subset_support hw
    simp only [l,mem_support_append_iff,support_reverse,List.mem_reverse] at hh
    exact hh.elim (fun h => h.elim (hp _) (fun h => ht _ (hj _ h))) (hq _)
  have h1 := (cons_isPath_iff ex l.bypass).mpr ⟨l.bypass_isPath,
    fun h => ho _ h (gate_iff.mp hx).1⟩
  have h2 := (cons_isPath_iff ey (cons ex l.bypass).reverse).mpr ⟨h1.reverse,by
    simp only [support_reverse,List.mem_reverse,support_cons,List.mem_cons]
    exact fun h => ho _ (h.resolve_left hn.symm) (gate_iff.mp hy).1⟩
  apply Jump.rev
  refine ⟨_,h2,by simp,?_⟩
  intro w hw h
  simp only [support_cons,List.mem_cons,support_reverse,List.mem_reverse] at hw
  exact hw.imp_right fun h' => h'.resolve_right (fun h' => ho _ h' h)

variable [Fintype V]
def Free (T : Finset V) (R : G.Walk c d) : Finset V := by
  classical
  exact univ.filter fun x => x ∉ T ∧ x ∉ R.support

lemma trim {p : G.Walk a x} (hp : Lands T R p) (hz : z ∉ p.support) :
    ∃ u ∈ T, ∃ q : G.Walk u x,
      (∀ w ∈ q.support, w = u ∨ w = x ∨ w ∈ Free T R) ∧ z ∉ q.support := by
  obtain ⟨u,hu,q,l,he,hq⟩ := prefix_hit (p := p.reverse) (T : Set V)
    ⟨_,p.reverse.end_mem_support,hp.1⟩
  have hsub : q.support ⊆ p.support := by
    intro v hv
    rw [← List.mem_reverse,← support_reverse,he]
    exact support_subset_support_append_left _ _ hv
  refine ⟨u,hu,q.reverse,?_,fun h => hz (hsub (by simpa using h))⟩
  intro w hw
  rw [support_reverse,List.mem_reverse] at hw
  by_cases ht : w ∈ T
  · exact .inl (hq _ hw ht)
  by_cases hh : w ∈ R.support
  · exact .inr (.inl (hp.2 _ (hsub hw) hh))
  exact .inr (.inr (mem_filter.mpr ⟨mem_univ _,ht,hh⟩))

lemma bridge (ht : ∀ v ∈ T, v ∉ R.support) (hl : Linked G T s)
    (ha : a ∈ T) (hb : b ∈ T) (hx : x ∈ R.support) (hy : y ∈ R.support)
    {p : G.Walk a x} {q : G.Walk b y}
    (hp : p.IsPath) (hq : q.IsPath)
    (hi : ∀ v ∈ p.support, v = a ∨ v = x ∨ v ∈ Free T R)
    (hj : ∀ v ∈ q.support, v = b ∨ v = y ∨ v ∈ Free T R)
    (hd : p.support.Disjoint q.support) : Jump R x y s := by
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

lemma long_jump (ht : ∀ v ∈ T, v ∉ R.support) (hl : Linked G T s)
    (hx : x ∈ Gates T R) (hy : y ∈ Gates T R)
    (hn : ∀ z, Stops T R z x → Stops T R z y → False) : Jump R x y s := by
  let : Nonempty V := ⟨x⟩
  have h : ∀ z, ∃ a ∈ (T : Set V), ∃ b ∈ ({x,y} : Set V), ∃ p : G.Walk a b,
      (∀ w ∈ p.support, w = a ∨ w = b ∨ w ∈ Free T R) ∧ z ∉ p.support := by
    intro z
    by_cases h : Stops T R z x
    · have h' : ¬Stops T R z y := hn z h
      unfold Stops at h'
      push Not at h'
      obtain ⟨a,p,hp,hz⟩ := h'
      obtain ⟨u,hu,q,hq⟩ := trim hp hz
      exact ⟨u,hu,y,by simp,q,hq⟩
    unfold Stops at h
    push Not at h
    obtain ⟨a,p,hp,hz⟩ := h
    obtain ⟨u,hu,q,hq⟩ := trim hp hz
    exact ⟨u,hu,x,by simp,q,hq⟩
  obtain ⟨a,ha,u,hu,b,hb,v,hv,p,q,hp,hq,hi,hj,hd⟩ := two_disjoint_paths_of_avoids_one G _ _ _ h
  have hne : u ≠ v := fun e => hd p.end_mem_support (e.symm ▸ q.end_mem_support)
  rcases pair_order hu hv hne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bridge ht hl ha hb (gate_iff.mp hx).1 (gate_iff.mp hy).1 hp hq hi hj hd
  exact (bridge ht hl ha hb (gate_iff.mp hy).1 (gate_iff.mp hx).1 hp hq hi hj hd).rev

end OP3440.Fans.Strong

namespace OP3440.Fans.Strong
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {m n k s : ℕ} {T A B : Finset V}

variable [Fintype V]

lemma covers (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    {D : Finset V} (hd : D.card < k)
    (h : ∀ x ∈ Gates T R, ∀ ⦃a : V⦄ (p : G.Walk a x), Lands T R p → ∃ w ∈ p.support, w ∈ D) :
    T ⊆ D := by
  intro a ha
  by_contra hn
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ R.support, y ∉ D := by
    by_contra! hh
    have ht := card_le_card (show R.support.toFinset ⊆ D from
      fun _ h => hh _ (List.mem_toFinset.mp h))
    rw [List.toFinset_card_of_nodup hr.support_nodup,length_support] at ht
    omega
  obtain ⟨p,hp⟩ := within_cut hG hd a hn y hy'
  obtain ⟨x,hx,q,r,he,hq⟩ := prefix_hit (p := p) {v | v ∈ R.support}
    ⟨_,p.end_mem_support,hy⟩
  have hl : Lands T R q := ⟨ha,hq⟩
  obtain ⟨w,hw,hw'⟩ := h x (gate_iff.mpr ⟨hx,_,q,hl⟩) q hl
  exact hp _ (by rw [he]; exact support_subset_support_append_left _ _ hw) hw'

lemma gate_size (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (ht : ∀ v ∈ T, v ∉ R.support) (hne : T.Nonempty) : k ≤ (Gates T R).card := by
  by_contra! h
  obtain ⟨a,ha⟩ := hne
  have h1 := covers (T := T) hG hr hk h (fun x hx _ p _ => ⟨x,p.end_mem_support,hx⟩) ha
  exact ht _ ha (gate_iff.mp h1).1

lemma surplus (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (ht : ∀ v ∈ T, v ∉ R.support) {f : V → V}
    (hf : ∀ x ∈ Gates T R, Stops T R (f x) x)
    (hb : ((Gates T R).image f).card < k) :
    ((Gates T R).image f).card + T.card*(k-((Gates T R).image f).card) ≤ (Gates T R).card := by
  classical
  let A := Gates T R
  let B := A.image f
  have htb : T ⊆ B := by
    apply covers hG hr hk hb
    intro x hx a p hp
    exact ⟨f x,hf _ hx _ hp,mem_image_of_mem _ hx⟩
  let F := fun v => A.filter (fun x => f x = v)
  have hbig : ∀ v ∈ B, 1 + (if v ∈ T then k-B.card else 0) ≤ (F v).card := by
    intro v hv
    by_cases h : v ∈ T
    · let D := (B.erase v) ∪ F v
      have hd : k ≤ D.card := by
        by_contra! hlt
        have h1 : T ⊆ D := by
          apply covers hG hr hk hlt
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
      change B.card < k at hb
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

lemma label_count (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (ht : ∀ v ∈ T, v ∉ R.support) (hs : s+1 ≤ T.card) {f : V → V}
    (hf : ∀ x ∈ Gates T R, Stops T R (f x) x) :
    k*(s+2) ≤ 2*(Gates T R).card + ((Gates T R).image f).card*s := by
  have ha := gate_size hG hr hk ht (card_pos.mp (by omega))
  by_cases hb : ((Gates T R).image f).card < k
  · have hh := surplus hG hr hk ht hf hb
    have ht' := Nat.mul_le_mul_right (k-((Gates T R).image f).card) hs
    have h1 := Nat.sub_add_cancel hb.le
    nlinarith only [hh,ht',ha,h1,congrArg (fun n => n*s) h1]
  nlinarith only [ha,Nat.mul_le_mul_right s (le_of_not_gt hb)]

end OP3440.Fans.Strong

namespace OP3440.Fans.Strong
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {m n k s : ℕ} {T A B : Finset V}


def span (R : G.Walk c d) (x y : V) : ℕ :=
  if pos R x < pos R y then pos R y - pos R x else pos R y + (R.length+1) - pos R x

lemma span_pos (hx : x ∈ R.support) (hy : y ∈ R.support) :
    0 < span R x y ∧ span R x y ≤ R.length+1 := by
  have := pos_lt _ hx
  have := pos_lt _ hy
  unfold span
  split <;> omega

lemma span_down (hx : x ∈ R.support) (hy : y ∈ R.support) (hz : z ∈ R.support)
    (h : span R x y < span R x z) : span R y z < span R x z := by
  have := pos_lt _ hx
  have := pos_lt _ hy
  have := pos_lt _ hz
  unfold span at *
  split_ifs at * <;> omega

lemma span_jump (r : Long R)
    (hm : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ R.length+1)
    (hx : x ∈ R.support) (hy : y ∈ R.support) (hn : x ≠ y) (h : Jump R x y n) :
    n+2 ≤ span R x y := by
  unfold span
  split
  next hlt => have := jump_bounds r hm hx hy hlt h; omega
  next hle =>
    have he : pos R x ≠ pos R y := fun e => hn (idx hx hy e)
    have := jump_bounds r hm hy hx (by omega) h.rev
    omega

lemma span_count (hA : ∀ x ∈ A, x ∈ R.support) (l : V → ℕ)
    (h : ∀ x ∈ A, ∀ y ∈ A, l x ≤ span R x y) : ∑ x ∈ A, l x ≤ R.length+1 := by
  classical
  let N := R.length+1
  let g := fun x i => (pos R x + i)%N
  let U := fun x => (range (l x)).image (g x)
  have hl : ∀ x ∈ A, l x ≤ N := fun x hx =>
    (h _ hx _ hx).trans (span_pos (hA _ hx) (hA _ hx)).2
  have hu : ∀ x ∈ A, (U x).card = l x := by
    intro x hx
    have hi : Set.InjOn (g x) (range (l x)) := by
      intro i hi j hj he
      have hi' : i < R.length+1 := (mem_range.mp hi).trans_le (hl _ hx)
      have hj' : j < R.length+1 := (mem_range.mp hj).trans_le (hl _ hx)
      have hp := pos_lt _ (hA _ hx)
      rcases lt_trichotomy i j with h'|h'|h'
      · exact (mod_neq hp hp hi' hj' (by omega) (by omega) he).elim
      · exact h'
      exact (mod_neq hp hp hj' hi' (by omega) (by omega) he.symm).elim
    unfold U
    rw [card_image_of_injOn hi,card_range]
  have hd : ∀ x ∈ A, ∀ y ∈ A, pos R x < pos R y → Disjoint (U x) (U y) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro t hx' hy'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
    obtain ⟨j,hj,he⟩ := mem_image.mp hy'
    have hi' := (mem_range.mp hi).trans_le (h _ hx _ hy)
    have hj' := (mem_range.mp hj).trans_le (h _ hy _ hx)
    rw [span,if_pos hxy] at hi'
    rw [span,if_neg (not_lt_of_gt hxy)] at hj'
    have h1 := pos_lt _ (hA _ hx)
    have h2 := pos_lt _ (hA _ hy)
    exact mod_neq h1 h2 (i := i) (j := j)
      (by omega) (by omega) (by omega) (by omega) he.symm
  have hp : (A : Set V).PairwiseDisjoint U := by
    intro x hx y hy hn
    rcases lt_or_gt_of_ne (show pos R x ≠ pos R y from fun he =>
      hn (idx (hA _ hx) (hA _ hy) he)) with h1|h1
    · exact hd _ hx _ hy h1
    exact (hd _ hy _ hx h1).symm
  have hsub : A.biUnion U ⊆ range N := by
    intro t ht
    obtain ⟨x,_,h'⟩ := mem_biUnion.mp ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp h'
    exact mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))
  have h1 := card_le_card hsub
  rw [card_biUnion hp,card_range,sum_congr rfl hu] at h1
  exact h1

lemma space (hA : ∀ x ∈ A, x ∈ R.support) (hn : 2 ≤ R.length+1)
    (hshort : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 ≤ span R x y) (f : V → V)
    (hb : 2 ≤ (A.image f).card)
    (hlong : ∀ x ∈ A, ∀ y ∈ A, f x ≠ f y → s+2 ≤ span R x y) :
    2*A.card + (A.image f).card*s ≤ R.length+1 := by
  classical
  let Z := A.filter fun x => ∀ y ∈ A, s+2 ≤ span R x y
  have hsub : A.image f ⊆ Z.image f := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨z,hz,hne⟩ : ∃ z ∈ A, f u ≠ f z := by
      by_contra! h
      have hsub : A.image f ⊆ {f u} := by
        intro w hw
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
        exact mem_singleton.mpr (h t ht).symm
      have := card_le_card hsub
      rw [card_singleton] at this
      omega
    let D := A.filter (fun x => f x = f u)
    obtain ⟨x,hx,hmin⟩ := exists_min_image D (fun x => span R x z)
      ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,he⟩
    intro y hy
    by_cases h : f x = f y
    · have h0 := hlong _ hx _ hz (he.symm ▸ hne : f x ≠ f z)
      have h1 := hmin y (mem_filter.mpr ⟨hy,h.symm.trans he⟩)
      exact h0.trans (le_of_not_gt (fun h' =>
        (span_down (hA _ hx) (hA _ hy) (hA _ hz) h').not_ge h1))
    exact hlong _ hx _ hy h
  have hz := (card_le_card hsub).trans card_image_le
  let l := fun x => 2 + if x ∈ Z then s else 0
  have hspan : ∀ x ∈ A, ∀ y ∈ A, l x ≤ span R x y := by
    intro x hx y hy
    unfold l
    split
    next h => rw [add_comm]; exact (mem_filter.mp h).2 _ hy
    next =>
      rw [add_zero]
      by_cases he : x = y
      · subst y
        simp [span,hn]
      exact hshort _ hx _ hy he
  have hcount := span_count hA l hspan
  have heq : A.filter (fun x => x ∈ Z) = Z :=
    Finset.ext fun _ => mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  unfold l at hcount
  rw [sum_add_distrib,← sum_filter,heq,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hcount
  simpa only [mul_comm A.card] using (Nat.add_le_add_left (Nat.mul_le_mul_right s hz) (A.card*2)).trans hcount

variable [Fintype V]

lemma main_bound (hG : simple_graph_is_k_connected G k) (hk : 2 ≤ k)
    (hr : Long R) (hsize : k ≤ R.length+1)
    (hm : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ R.length+1)
    (ht : ∀ v ∈ T, v ∉ R.support) (hs : s+1 ≤ T.card) (hl : Linked G T s) :
    k*(s+2) ≤ R.length+1 := by
  classical
  let A := Gates T R
  have hA : ∀ x ∈ A, x ∈ R.support := fun _ hx => (gate_iff.mp hx).1
  have hsmall : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 ≤ span R x y :=
    fun x hx y hy hn => span_jump hr hm (hA _ hx) (hA _ hy) hn (short_jump ht hl hx hy hn)
  by_cases h0 : s = 0
  · subst s
    have ha : k ≤ A.card := gate_size hG hr.1 hsize ht (card_pos.mp (by omega))
    have hh := span_count hA (fun _ => 2) (by
      intro x hx y hy
      by_cases he : x = y
      · subst y
        simpa [span] using (show 2 ≤ R.length+1 by omega)
      exact hsmall x hx y hy he)
    rw [sum_const,smul_eq_mul] at hh
    exact (Nat.mul_le_mul_right 2 ha).trans hh
  obtain ⟨f,hf,hf'⟩ := labels T R
  have hB : 2 ≤ (A.image f).card := by
    by_contra! hn
    have hsub : T ⊆ A.image f := by
      apply covers hG hr.1 hsize (by omega)
      intro x hx a p hp
      exact ⟨f x,hf _ hx _ hp,mem_image_of_mem _ hx⟩
    have := card_le_card hsub
    omega
  refine (label_count hG hr.1 hsize ht hs hf).trans (space hA (by omega) hsmall f hB ?_)
  intro x hx y hy hn
  exact span_jump hr hm (hA _ hx) (hA _ hy) (fun e => hn (congrArg f e))
    (long_jump ht hl hx hy (fun z h1 h2 => hn (hf' x hx y hy z h1 h2)))

end OP3440.Fans.Strong

theorem op3440_exterior_set_circumference {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {c : V} (C : G.Walk c c) (hC : C.IsCycle)
    (hmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (T : Finset V) (ht : ∀ v ∈ T, v ∉ C.support)
    (s : ℕ) (hs : s+1 ≤ T.card)
    (hl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      ∃ p : G.Walk x y, p.IsPath ∧ (∀ v ∈ p.support, v ∈ T) ∧ s ≤ p.length) :
    k*(s+2) ≤ C.length := by
  classical
  have h1 := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hmax
  have he := SimpleGraph.Walk.length_dropLast_add_one hC.not_nil
  have hm := OP3440.edge_max (SimpleGraph.Walk.adj_penultimate hC.not_nil) he (by omega) hmax
  rw [← he]
  exact OP3440.Fans.Strong.main_bound (R := C.dropLast) hG hk ⟨hC.isPath_dropLast,hm⟩
    (by omega) (fun x D hd => (hmax x D hd).trans_eq he.symm)
    (fun v h h' => ht _ h ((OP3440.mem_dl hC v).mp h')) hs hl
