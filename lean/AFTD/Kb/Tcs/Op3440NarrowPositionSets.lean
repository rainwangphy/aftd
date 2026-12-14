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
import AFTD.Kb.Tcs.Op3440VariableFanCircumference
import AFTD.Kb.Tcs.Op3440IntervalCircumference
import AFTD.Kb.Tcs.Op3440ExteriorPositionSets
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.M

/-!
# op3440_narrow_position_sets

Topic: graphs   Node: 034f6f22e6a6

Provenance: helper lemma. Campaign bottleneck for OP-3440, arXiv:2612.14683, Conjecture 1. Permit arbitrarily small groups in the position-set method. Motivated by experiment 61244 and op3440_mixed_intersection_graded_set.

Let C be a longest cycle in a finite k-connected simple graph for k≥3. Let T be a nonempty connected set outside C. Assign a subset A(i) of T to each integer position from 0 through n. Distinct subsets are disjoint, and each occurs in one consecutive block. A set of size p occurs at most p times, except that a set different from A(0) of size at least two may occur p+1 times. For each set A there are at most two vertices outside A that collectively meet every simple path outside C from A to T minus A. For A(0) at most one vertex suffices. For every ordered pair i,j and distinct a in A(i), b in A(j), there is a simple path inside T from a to b of length at least i−j. Then C has more than (k−1)(n+2) edges.
-/

namespace OP3440.Fans.Strong.Paired.Layer.Tower.Narrow
open SimpleGraph SimpleGraph.Walk Finset Rect Sweep
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V]
  {a b c d u v w x y z : V} {R : G.Walk c d} {C : G.Walk c c} {P : G.Walk a b}
  {s k n i m h t l : ℕ} {T A B D X Y : Finset V} {f g j : V → V}

lemma return_cover (hG : simple_graph_is_k_connected G k) (hr : R.IsPath)
    (hk : k ≤ R.length+1) (ht : ∀ v ∈ T, v ∉ R.support) (hc : m+D.card ≤ k)
    (hd : ∀ x ∈ A, x ∉ D)
    (hsep : ∀ a ∈ A, ∀ b ∈ T, b ∉ A → ∀ p : G.Walk a b, p.IsPath →
      (∀ v ∈ p.support, v ∉ R.support) → ∃ v ∈ p.support, v ∈ D)
    {B : Finset V} (hb : B.card < m)
    (hit : ∀ x ∈ Gates A (T \ A) R, ∀ ⦃a⦄ (p : G.Walk a x), Lands A (T \ A) R p →
      ∃ w ∈ p.support, w ∈ B) : A ⊆ B := by
  classical
  let E := Gates A (T \ A) R
  have hsize : (B ∪ D).card < k := lt_of_le_of_lt (card_union_le ..) (by omega)
  have hsub : A ⊆ B ∪ D := by
    apply Strong.covers hG hr hk hsize
    intro x hx a p hp
    have hh' := p.bypass_isPath
    have hr' := hp.simplify
    suffices ∃ w ∈ p.bypass.support, w ∈ B ∪ D by
      obtain ⟨w,hw,hm⟩ := this
      exact ⟨w,p.support_bypass_subset_support hw,hm⟩
    generalize p.bypass = q at hh' hr' ⊢
    by_cases hh : ∀ v ∈ q.support, v ∉ T \ A
    · have hl : Lands A (T \ A) R q := ⟨hr'.1,hr'.2,hh⟩
      have hx' : x ∈ E := gate_iff.mpr ⟨(Strong.gate_iff.mp hx).1,a,q,hl⟩
      obtain ⟨w,hw,hw'⟩ := hit x hx' q hl
      exact ⟨w,hw,mem_union_left _ hw'⟩
    push Not at hh
    obtain ⟨b,hb,hb'⟩ := hh
    obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp hb
    have ho : ∀ v ∈ l.bypass.support, v ∉ R.support := by
      intro v hv hv'
      have h' := hr'.2 v (support_subset_support_append_left _ _ (l.support_bypass_subset_support hv)) hv'
      have hn : v ≠ b := fun e => ht b (mem_sdiff.mp hb').1 (e ▸ hv')
      exact hh'.ne_of_mem_support_of_append hn (l.support_bypass_subset_support hv) (h'.symm ▸ r.end_mem_support) rfl
    obtain ⟨v,hv,hv'⟩ := hsep _ hp.1 _ (mem_sdiff.mp hb').1 (mem_sdiff.mp hb').2
      l.bypass l.bypass_isPath ho
    exact ⟨v,support_subset_support_append_left _ _ (l.support_bypass_subset_support hv),mem_union_right _ hv'⟩
  exact fun v hv => (mem_union.mp (hsub hv)).resolve_right (hd _ hv)

noncomputable def fringe (G : SimpleGraph V) (T A : Finset V) : Finset V := by
  classical
  exact univ.filter fun x => x ∉ T ∧ ∃ a ∈ A, G.Adj a x

lemma fringed : u ∈ fringe G T A ↔ u ∉ T ∧ ∃ a ∈ A, G.Adj a u := by
  classical
  simp only [fringe,mem_filter,mem_univ,true_and]

lemma lift_tail (ht : ∀ v ∈ T, v ∉ R.support) (ha : A ⊆ T) {q : G.Walk u x}
    (hq : Lands (fringe G T A) T R q) :
    ∃ a ∈ A, ∃ e : G.Adj a u, Lands A (T \ A) R (cons e q) := by
  obtain ⟨_,a,ha',e⟩ := fringed.mp hq.1
  refine ⟨a,ha',e,ha',?_,?_⟩
  · intro w hw hw'
    exact hq.2.1 _ ((List.mem_cons.mp hw).resolve_left (fun he => ht _ (ha ha') (he ▸ hw'))) hw'
  intro w hw hw'
  obtain ⟨hwT,hwA⟩ := mem_sdiff.mp hw'
  exact hq.2.2 _ ((List.mem_cons.mp hw).resolve_left (fun he => hwA (he.symm ▸ ha'))) hwT

lemma lower_tail (ht : ∀ v ∈ T, v ∉ R.support) (ha : A ⊆ T) (hx : x ∈ R.support)
    {p : G.Walk a x} (hp : Lands A (T \ A) R p) :
    ∃ u, ∃ q : G.Walk u x, Lands (fringe G T A) T R q ∧ q.support ⊆ p.support := by
  obtain ⟨u,hu,q,hs,hi⟩ := trim hp (B := T) (fun _ h h' => mem_sdiff.mpr ⟨h,h'⟩)
  have he := make_leg ht (ha hu) hx q.bypass_isPath (fun _ h => hi _ (q.support_bypass_subset_support h))
  have hn : u ≠ x := fun h => ht _ (ha hu) (h.symm ▸ hx)
  obtain ⟨v,e,t,eq⟩ := exists_eq_cons_of_ne hn q.bypass
  rw [eq] at he
  have off (w) (h : w ∈ t.support) : w ∉ T := by
    intro hw
    have h' := he.left _ (List.mem_cons_of_mem _ h) hw
    exact ((cons_isPath_iff ..).mp he.path).2 (h' ▸ h)
  refine ⟨v,t,⟨fringed.mpr ⟨off _ t.start_mem_support,_,hu,e⟩,
    fun _ h => he.right _ (List.mem_cons_of_mem _ h),off⟩,?_⟩
  intro w hw
  exact hs (q.support_bypass_subset_support (by rw [eq]; exact List.mem_cons_of_mem _ hw))

lemma first_iff (ht : ∀ v ∈ T, v ∉ R.support) (ha : A ⊆ T) :
    x ∈ Gates (fringe G T A) T R ↔ x ∈ Gates A (T \ A) R := by
  constructor
  · intro hx
    obtain ⟨hx,u,q,hq⟩ := gate_iff.mp hx
    obtain ⟨a,_,e,he⟩ := lift_tail ht ha hq
    exact gate_iff.mpr ⟨hx,a,_,he⟩
  intro hx
  obtain ⟨hx,a,p,hp⟩ := gate_iff.mp hx
  obtain ⟨u,q,hq,_⟩ := lower_tail ht ha hx hp
  exact gate_iff.mpr ⟨hx,u,q,hq⟩

lemma down_stop (ht : ∀ v ∈ T, v ∉ R.support) (ha : A ⊆ T) (hx : x ∈ R.support)
    (hz : Stops (fringe G T A) T R z x) : Stops A (T \ A) R z x := by
  intro a p hp
  obtain ⟨u,q,hq,hs⟩ := lower_tail ht ha hx hp
  exact hs (hz _ hq)

structure Group (T : Finset V) (R : G.Walk c d) (A X : Finset V) (f : V → V) (m : ℕ) : Prop where
  sub : X ⊆ Gates A (T \ A) R
  earlier : ∀ y ∈ X, ∀ x ∈ Gates A (T \ A) R, pos R x < pos R y →
    ∀ z, Stops (fringe G T A) T R z x → Stops (fringe G T A) T R z y → False
  same : ∀ x ∈ X, ∀ y ∈ X, ∀ z, Stops A (T \ A) R z x → Stops A (T \ A) R z y → f x = f y
  size : m ≤ X.card
  covers : (X.image f).card < m → A ⊆ X.image f
  surplus : (X.image f).card < m → (X.image f).card + A.card*(m-(X.image f).card) ≤ X.card

lemma group (hG : simple_graph_is_k_connected G k) (hr : R.IsPath)
    (hk : k ≤ R.length+1) (ht : ∀ v ∈ T, v ∉ R.support) (hc : m+D.card ≤ k)
    (ha : A ⊆ T) (ha' : A.Nonempty) (hd : ∀ x ∈ A, x ∉ D)
    (hsep : ∀ a ∈ A, ∀ b ∈ T, b ∉ A → ∀ p : G.Walk a b, p.IsPath →
      (∀ v ∈ p.support, v ∉ R.support) → ∃ v ∈ p.support, v ∈ D) :
    ∃ X f, Group T R A X f m := by
  classical
  let E := Gates A (T \ A) R
  obtain ⟨f,hf,hf'⟩ := labels A (T \ A) R
  obtain ⟨g,hg,hg'⟩ := labels (fringe G T A) T R
  let X := E.filter fun y => ∀ x ∈ E, g x = g y → pos R y ≤ pos R x
  have hX : X ⊆ E := filter_subset _ _
  have hg0 (x) (hx : x ∈ E) : g x ∉ T ∧ Stops A (T \ A) R (g x) x := by
    have hh := (first_iff ht ha).mpr hx
    obtain ⟨hr,u,q,hq⟩ := gate_iff.mp hh
    exact ⟨hq.2.2 _ (hg _ hh _ hq),down_stop ht ha hr (hg _ hh)⟩
  have rep (x) (hx : x ∈ E) : ∃ y ∈ X, g y = g x ∧ f y = f x := by
    obtain ⟨y,hy,hmin⟩ := exists_min_image (E.filter fun v => g v = g x) (pos R)
      ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact ⟨y,mem_filter.mpr ⟨hy,fun z hz h => hmin z (mem_filter.mpr
      ⟨hz,h.trans he⟩)⟩,he,hf' _ hy _ hx (g y) (hg0 _ hy).2 (by rw [he]; exact (hg0 _ hx).2)⟩
  let B := X.image f
  have hmem (x) (hx : x ∈ E) : f x ∈ B := by
    obtain ⟨y,hy,_,he⟩ := rep x hx
    exact mem_image.mpr ⟨y,hy,he⟩
  have htb (hb : B.card < m) : A ⊆ B := by
    apply return_cover hG hr hk ht hc hd hsep hb
    intro x hx a p hp
    exact ⟨f x,hf _ hx _ hp,hmem _ hx⟩
  have hsur (hb : B.card < m) : B.card+A.card*(m-B.card) ≤ X.card := by
    let F := fun v => X.filter (fun x => f x = v)
    have hbig : ∀ v ∈ B, 1 + (if v ∈ A then m-B.card else 0) ≤ (F v).card := by
      intro v hv
      by_cases h : v ∈ A
      · let J := B.erase v ∪ (F v).image g
        have hj : m ≤ J.card := by
          by_contra! hlt
          have h1 : A ⊆ J := by
            apply return_cover hG hr hk ht hc hd hsep hlt
            intro x hx a p hp
            by_cases e : f x = v
            · obtain ⟨y,hy,hg',hf'⟩ := rep x hx
              exact ⟨g x,(hg0 _ hx).2 _ hp,mem_union_right _
                (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hf'.trans e⟩,hg'⟩)⟩
            exact ⟨f x,hf _ hx _ hp,mem_union_left _ (mem_erase.mpr ⟨e,hmem _ hx⟩)⟩
          obtain ⟨x,hx,he⟩ := mem_image.mp ((mem_union.mp (h1 h)).resolve_left (notMem_erase _ _))
          exact (hg0 _ (hX (mem_filter.mp hx).1)).1 (he.symm ▸ ha h)
        have h1 := hj.trans (card_union_le _ _)
        have h2 := card_erase_add_one hv
        have h3 : ((F v).image g).card ≤ (F v).card := card_image_le
        rw [if_pos h]
        omega
      rw [if_neg h,add_zero]
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    have h1 := sum_le_sum (s := B) hbig
    have h2 : ∑ v ∈ B, (F v).card = X.card := by
      unfold F
      rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr]
      exact fun _ hx => mem_image_of_mem _ hx
    have h3 : B.filter (fun v => v ∈ A) = A := by
      ext v
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨htb hb h,h⟩⟩
    rw [h2,sum_add_distrib,← sum_filter,h3,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at h1
    exact h1
  refine ⟨X,f,hX,?_,fun _ hx _ hy => hf' _ (hX hx) _ (hX hy),?_,htb,hsur⟩
  · intro y hy x hx hlt z h1 h2
    exact hlt.not_ge ((mem_filter.mp hy).2 _ hx (hg' _ ((first_iff ht ha).mpr hx)
      _ ((first_iff ht ha).mpr (hX hy)) z h1 h2))
  by_cases h : B.card < m
  · have h1 := hsur h
    have h2 := Nat.mul_le_mul_right (m-B.card) (show 1 ≤ A.card from card_pos.mpr ha')
    rw [one_mul] at h2
    omega
  exact le_trans (le_of_not_gt h) card_image_le

lemma prepend (ht : ∀ v ∈ T, v ∉ R.support) (ha : A ⊆ T) (hu : u ∈ fringe G T A)
    (hx : x ∈ R.support) (hu' : u ∈ R.support → u = x) {p : G.Walk u x} (hp : p.IsPath)
    (hi : ∀ v ∈ p.support, v = u ∨ v = x ∨ v ∈ Free T R) :
    ∃ a ∈ A, ∃ q : G.Walk a x, Leg T R q ∧ ∀ z ∈ q.support, z ∉ T → z ∈ p.support := by
  obtain ⟨hu,a,h,e⟩ := fringed.mp hu
  have ho (v) (hv : v ∈ p.support) : v ∉ T := by
    rcases hi v hv with rfl|rfl|hf
    · exact hu
    · exact fun h => ht _ h hx
    exact (mem_filter.mp hf).2.1
  refine ⟨a,h,cons e p,⟨ha h,hx,(cons_isPath_iff _ _).mpr ⟨hp,fun hv => ho _ hv (ha h)⟩,?_,?_⟩,?_⟩
  · intro v hv hv'
    exact (List.mem_cons.mp hv).resolve_right (fun h => ho _ h hv')
  · intro v hv hv'
    have hvp := (List.mem_cons.mp hv).resolve_left (fun he => ht _ (ha h) (he ▸ hv'))
    rcases hi v hvp with he|he|hf
    · exact he.trans (hu' (he ▸ hv'))
    · exact he
    exact ((mem_filter.mp hf).2.2 hv').elim
  intro v hv hv'
  exact (List.mem_cons.mp hv).resolve_left (fun he => hv' (he.symm ▸ ha h))

omit [Fintype V] in
lemma splice_roots {p : G.Walk a x} {q : G.Walk b y} {r : G.Walk u v}
    (hp : Leg T R p) (hq : Leg T R q) (hr : Leg T R r)
    (hd : ∀ z ∈ p.support, z ∈ q.support → z ∈ T)
    (hua : u ≠ a) (hub : u ≠ b) (hv : v = x ∨ v = y) :
    (∃ l : G.Walk u x, Leg T R l ∧ l.support.Disjoint q.support) ∨
    (∃ l : G.Walk u y, Leg T R l ∧ l.support.Disjoint p.support) := by
  let S : Set V := {z | z ∈ p.support ∨ z ∈ q.support}
  have hv' : v ∈ S := hv.elim (fun e => Or.inl (e.symm ▸ p.end_mem_support))
    (fun e => Or.inr (e.symm ▸ q.end_mem_support))
  obtain ⟨w,hw,t,l,rfl,hi⟩ := prefix_hit (p := r) S ⟨_,r.end_mem_support,hv'⟩
  have h1 (z) (hz : z ∈ t.support) := hr.left z (support_subset_support_append_left _ _ hz)
  have h2 (z) (hz : z ∈ t.support) (hz' : z ∈ R.support) : z = w := by
    have he := hr.right z (support_subset_support_append_left _ _ hz) hz'
    exact hi _ hz (he.symm ▸ hv')
  have hout : w ∉ T := by
    intro h
    have hu := h1 w t.end_mem_support h
    exact hw.elim (fun hw => hua (hu.symm.trans (hp.left _ hw h)))
      (fun hw => hub (hu.symm.trans (hq.left _ hw h)))
  rcases hw with hw|hw
  · obtain ⟨m,hm,hs⟩ := graft hp hw hr.start h1 h2
    left
    refine ⟨m,hm,?_⟩
    intro z hz hz'
    rcases hs z hz with h|h
    · exact hout (hd _ hw ((hi _ h (.inr hz')) ▸ hz'))
    have he := hd _ h hz'
    exact hub ((hm.left _ hz he).symm.trans (hq.left _ hz' he))
  obtain ⟨m,hm,hs⟩ := graft hq hw hr.start h1 h2
  right
  refine ⟨m,hm,?_⟩
  intro z hz hz'
  rcases hs z hz with h|h
  · exact hout (hd _ ((hi _ h (.inl hz')) ▸ hz') hw)
  have he := hd _ hz' h
  exact hua ((hm.left _ hz he).symm.trans (hp.left _ hz' he))

lemma across (ht : ∀ v ∈ T, v ∉ R.support) (ha : A ⊆ T) (hb : B ⊆ T) (hdis : Disjoint A B)
    (hX : Group T R A X f m) (hY : Group T R B Y g n)
    (hx : x ∈ X) (hy : y ∈ Y) (hlt : pos R x < pos R y) :
    ∃ a ∈ A, ∃ b ∈ B, Duo T R x y a b ∨ Duo T R y x a b := by
  obtain ⟨u,hu,r,hr⟩ := reach ht ha (hX.sub hx)
  obtain ⟨v,hv,s,hs⟩ := reach ht hb (hY.sub hy)
  by_cases h : x ∈ Gates B (T \ B) R
  · let U := (fringe G T B).filter fun z => z ∈ R.support → z = x ∨ z = y
    have ext (z w) (hw : w = x ∨ w = y) (hf : Stops U T R z w) :
        Stops (fringe G T B) T R z w := by
      intro a p hp
      apply hf p
      exact ⟨mem_filter.mpr ⟨hp.1,fun hr => (hp.2.1 _ p.start_mem_support hr).symm ▸ hw⟩,hp.2⟩
    obtain ⟨l,hl,t,ht',p,q,hp,hq,hi,hj,hd⟩ := two_legs (B := T) (T := U) (D := T) (R := R)
      (x := x) (y := y) (fun _ h _ => h) (fun z h1 h2 =>
        hY.earlier _ hy _ h hlt z (ext _ _ (.inl rfl) h1) (ext _ _ (.inr rfl) h2))
    obtain ⟨a,ha',p',hp',hp''⟩ := prepend ht hb (mem_filter.mp hl).1 hr.stop
      (fun h => ((mem_filter.mp hl).2 h).resolve_right (fun e =>
        hd p.start_mem_support (e.symm ▸ q.end_mem_support))) hp hi
    obtain ⟨b,hb',q',hq',hq''⟩ := prepend ht hb (mem_filter.mp ht').1 hs.stop
      (fun h => ((mem_filter.mp ht').2 h).resolve_left (fun e =>
        hd (e.symm ▸ p.end_mem_support) q.start_mem_support)) hq hj
    have hc (z) (h1 : z ∈ p'.support) (h2 : z ∈ q'.support) : z ∈ T := by
      by_contra h
      exact hd (hp'' z h1 h) (hq'' z h2 h)
    have hn (a) (h : a ∈ B) : u ≠ a := fun e => Finset.disjoint_left.mp hdis hu (e.symm ▸ h)
    rcases splice_roots hp' hq' hr hc (hn _ ha') (hn _ hb') (.inl rfl) with ⟨l,hl,hl'⟩|⟨l,hl,hl'⟩
    · exact ⟨u,hu,b,hb',.inl ⟨l,q',hl,hq',hl'⟩⟩
    exact ⟨u,hu,a,ha',.inr ⟨l,p',hl,hp',hl'⟩⟩
  exact ⟨u,hu,v,hv,.inl ⟨r,s,hr,hs,fun _ h1 h2 => h (common hv hs hr h2 h1)⟩⟩

lemma across_via (ht : ∀ v ∈ T, v ∉ R.support) (ha : A ⊆ T) (hb : B ⊆ T)
    (hX : Group T R A X f m) (hY : Group T R B Y g n)
    (hx : x ∈ X) (hy : y ∈ Y) (hne : x ≠ y)
    (hd : Disjoint A B ∨ (A = B ∧ y ∈ X ∧ f x ≠ f y))
    (hl : ∀ a ∈ A, ∀ b ∈ B, a ≠ b →
      ∃ r : G.Walk a b, r.IsPath ∧ (∀ v ∈ r.support, v ∈ T) ∧ s ≤ r.length) :
    Via T R x y s := by
  have h1 := (gate_iff.mp (hX.sub hx)).1
  have h2 := (gate_iff.mp (hY.sub hy)).1
  rcases hd with hd|⟨rfl,hy',hne'⟩
  · rcases lt_or_gt_of_ne (show pos R x ≠ pos R y from fun h => hne (idx h1 h2 h)) with h|h
    · obtain ⟨a,hu,b,hv,he⟩ := across ht ha hb hd hX hY hx hy h
      rcases he with he|he
      · exact duo_via ht he (hl _ hu _ hv)
      exact (duo_via ht he (hl _ hu _ hv)).rev
    obtain ⟨a,hu,b,hv,he⟩ := across ht hb ha hd.symm hY hX hy hx h
    have hrev : a ≠ b → ∃ r : G.Walk a b, r.IsPath ∧ (∀ v ∈ r.support, v ∈ T) ∧ s ≤ r.length := by
      intro hn
      obtain ⟨q,hq,hw,hq'⟩ := hl _ hv _ hu hn.symm
      exact ⟨q.reverse,hq.reverse,fun _ h => hw _ (by simpa using h),by simpa using hq'⟩
    rcases he with he|he
    · exact (duo_via ht he hrev).rev
    exact duo_via ht he hrev
  obtain ⟨a,h1,b,h2,hd⟩ := duo_of_switch ht ha h1 h2
    (fun _ h h' => hne' (hX.same _ hx _ hy' _ h h'))
  exact duo_via ht hd (hl _ h1 _ h2)

def quota (k : ℕ) (U B : Finset V) := if B = U then k-1 else k-2

structure Plan (T : Finset V) (R : G.Walk c d) (k n : ℕ) where
  high : 3 ≤ k
  away : ∀ v ∈ T, v ∉ R.support
  link : Linked G T 0
  live : T.Nonempty
  A : ℕ → Finset V
  inside : ∀ i ≤ n, A i ⊆ T
  dis : ∀ i ≤ n, ∀ j ≤ n, A i = A j ∨ Disjoint (A i) (A j)
  convex : ∀ i j l : ℕ, i ≤ j → j ≤ l → l ≤ n → A i = A l → A i = A j
  width : ∀ i j : ℕ, i ≤ j → j ≤ n → A i = A j →
    j+1 ≤ i+(A i).card ∨ (A i ≠ A 0 ∧ 2 ≤ (A i).card ∧ j ≤ i+(A i).card)
  far : ∀ i ≤ n, ∀ j ≤ n, ∀ a ∈ A i, ∀ b ∈ A j, a ≠ b →
    ∃ r : G.Walk a b, r.IsPath ∧ (∀ v ∈ r.support, v ∈ T) ∧ i ≤ r.length+j
  Z : Finset V → Finset V
  F : Finset V → V → V
  tag : ∀ i ≤ n, Group T R (A i) (Z (A i)) (F (A i)) (quota k (A 0) (A i))
  X : Finset V
  lo : V → ℕ
  hi : V → ℕ
  first : ∀ x ∈ X, lo x ≤ n ∧ x ∈ Z (A (lo x))
  last : ∀ x ∈ X, hi x ≤ n ∧ x ∈ Z (A (hi x))
  hit : ∀ i ≤ n, ∀ x ∈ Z (A i), x ∈ X ∧ lo x ≤ i ∧ i ≤ hi x
  onC : ∀ x ∈ X, x ∈ R.support
  j : V → V
  next : ∀ x ∈ X, j x ∈ X ∧ ∀ y ∈ X, span R x (j x) ≤ span R x y
  diff : ∀ x ∈ X, x ≠ j x
  inj : Set.InjOn j ↑X

namespace Plan
variable (p : Plan T R k n)

def plate (x : V) := p.A (p.lo x)
def insideOne (x : V) : Prop := p.A (p.lo x) = p.A (p.hi x)
def stuck (x : V) : Prop :=
  p.insideOne x ∧ p.insideOne (p.j x) ∧ p.plate x = p.plate (p.j x) ∧
    p.F (p.plate x) x = p.F (p.plate x) (p.j x)

noncomputable def bad : Finset V := by
  classical
  exact p.X.filter p.stuck

lemma is_bad : x ∈ p.bad ↔ x ∈ p.X ∧ p.stuck x := by
  classical
  simp only [bad,mem_filter]

lemma endpoints (hx : x ∈ p.X) : p.lo x ≤ p.hi x :=
  (p.hit _ (p.first _ hx).1 _ (p.first _ hx).2).2.2

lemma own (hx : x ∈ p.bad) (hi : i ≤ n) (hxi : x ∈ p.Z (p.A i)) : p.plate x = p.A i := by
  obtain ⟨_,h1,h2⟩ := p.hit _ hi _ hxi
  obtain ⟨hx,hb⟩ := p.is_bad.mp hx
  exact p.convex _ _ _ h1 h2 (p.last _ hx).1 hb.1

lemma charge_bad (hx : x ∈ p.bad) (hi : i ≤ n) (hxi : x ∈ p.Z (p.A i)) :
    p.j x ∈ p.Z (p.A i) ∧ p.F (p.A i) x = p.F (p.A i) (p.j x) := by
  have he := p.own hx hi hxi
  obtain ⟨hx,hb⟩ := p.is_bad.mp hx
  rw [← he]
  exact ⟨by rw [hb.2.2.1]; exact (p.first _ (p.next _ hx).1).2,hb.2.2.2⟩

lemma fixed (hx : x ∈ p.bad) : p.lo x = p.lo (p.j x) ∧ p.hi x = p.hi (p.j x) := by
  obtain ⟨hx,hx',hy',he,_⟩ := p.is_bad.mp hx
  have hy := (p.next x hx).1
  have h1 := p.first _ hx
  have h2 := p.first _ hy
  have h3 := p.last _ hx
  have h4 := p.last _ hy
  unfold plate at he
  unfold insideOne at hx' hy'
  have he' := hx'.symm.trans (he.trans hy')
  exact ⟨le_antisymm (p.hit _ h2.1 _ (he ▸ h1.2)).2.1
    (p.hit _ h1.1 _ (he.symm ▸ h2.2)).2.1,
    le_antisymm (p.hit _ h3.1 _ (he'.symm ▸ h4.2)).2.2 (p.hit _ h4.1 _ (he' ▸ h3.2)).2.2⟩

lemma allgate (hx : x ∈ p.X) : x ∈ Strong.Gates T R := by
  have h := p.first _ hx
  obtain ⟨u,hu,q,hq⟩ := reach p.away (p.inside _ h.1) ((p.tag _ h.1).sub h.2)
  exact Strong.gate_iff.mpr ⟨hq.stop,u,q,hq.start,hq.right⟩

lemma via_pair (hx : x ∈ p.X) (hy : y ∈ p.X) (hn : x ≠ y)
    (h : p.A (p.hi x) = p.A (p.lo y) →
      p.F (p.A (p.hi x)) x ≠ p.F (p.A (p.hi x)) y) :
    Via T R x y (p.hi x - p.lo y) := by
  obtain ⟨hi,hx'⟩ := p.last _ hx
  obtain ⟨hl,hy'⟩ := p.first _ hy
  apply across_via p.away (p.inside _ hi) (p.inside _ hl) (p.tag _ hi) (p.tag _ hl) hx' hy' hn
  · rcases p.dis _ hi _ hl with he|he
    · exact .inr ⟨he,by rw [he]; exact hy',h he⟩
    exact .inl he
  intro a ha b hb hn
  obtain ⟨q,hq,hv,hq'⟩ := p.far _ hi _ hl _ ha _ hb hn
  exact ⟨q,hq,hv,by omega⟩

lemma order_equal (hx : x ∈ p.X) (hy : y ∈ p.X)
    (he : p.A (p.hi x) = p.A (p.lo y)) :
    p.lo x ≤ p.lo y ∧ p.hi x ≤ p.hi y := by
  obtain ⟨hi,hx'⟩ := p.last _ hx
  obtain ⟨hl,hy'⟩ := p.first _ hy
  exact ⟨(p.hit _ hl _ (he ▸ hx')).2.1,(p.hit _ hi _ (he.symm ▸ hy')).2.2⟩

noncomputable def cost (x : V) :=
  if x ∈ p.bad then 0 else max (p.hi x - p.lo (p.j x)) (p.hi (p.j x) - p.lo x)

lemma full (hx : x ∈ p.X) (hn : x ∉ p.bad) : Via T R x (p.j x) (p.cost x) := by
  have hy := (p.next _ hx).1
  have he := p.diff _ hx
  rw [cost,if_neg hn]
  by_cases h1 : p.A (p.hi x) = p.A (p.lo (p.j x))
  · have h2 := p.order_equal hx hy h1
    by_cases h3 : p.A (p.hi (p.j x)) = p.A (p.lo x)
    · have h4 := p.order_equal hy hx h3
      have e1 : p.lo x = p.lo (p.j x) := by omega
      have e2 : p.hi x = p.hi (p.j x) := by omega
      rw [max_eq_left (by omega)]
      apply p.via_pair hx hy he
      intro _ hh
      apply hn
      apply p.is_bad.mpr
      refine ⟨hx,?_,?_,?_,?_⟩
      · unfold insideOne; rw [h1,e1]
      · unfold insideOne; rw [h3,e1]
      · unfold plate; rw [e1]
      · unfold plate; rw [e1,← h1]; exact hh
    rw [max_eq_right (by omega)]
    exact (p.via_pair hy hx he.symm (fun h => (h3 h).elim)).rev
  by_cases h3 : p.A (p.hi (p.j x)) = p.A (p.lo x)
  · have h4 := p.order_equal hy hx h3
    rw [max_eq_left (by omega)]
    exact p.via_pair hx hy he (fun h => (h1 h).elim)
  rcases le_total (p.hi x - p.lo (p.j x)) (p.hi (p.j x) - p.lo x) with hh|hh
  · rw [max_eq_right hh]
    exact (p.via_pair hy hx he.symm (fun h => (h3 h).elim)).rev
  rw [max_eq_left hh]
  exact p.via_pair hx hy he (fun h => (h1 h).elim)

noncomputable def active (i : ℕ) :=
  p.X.filter fun x => x ∉ p.bad ∧ p.lo x ≤ i ∧ i ≤ p.hi x
def uphill (i : ℕ) :=
  p.X.filter fun x => p.lo x+p.hi x < i ∧ i ≤ p.lo (p.j x)+p.hi (p.j x)
noncomputable def lack (i : ℕ) := k-1 - ((p.active i).card+(p.uphill i).card)
noncomputable def losses (B : Finset V) := p.bad.filter fun x => p.plate x = B

lemma initial : k-1 ≤ (p.Z (p.A 0)).card := by
  simpa [quota] using (p.tag 0 (Nat.zero_le _)).size

lemma size : k-1 ≤ p.X.card :=
  p.initial.trans (card_le_card (fun _ h => (p.hit 0 (Nat.zero_le _) _ h).1))

lemma rise (hi : i ≤ n) (h : (p.active i).card < k-1) (hn : p.A i ≠ p.A 0) :
    1 ≤ (p.uphill i).card := by
  have h1 : ¬p.Z (p.A 0) ⊆ p.active i := fun hs => h.not_ge (p.initial.trans (card_le_card hs))
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr h1
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hX,hl,_⟩ := p.hit _ (Nat.zero_le n) _ hx
  have hh : p.hi x < i := by
    by_contra! hge
    apply hx'
    apply mem_filter.mpr
    refine ⟨hX,?_,by omega,hge⟩
    intro h
    have h2 := (p.is_bad.mp h).2.1
    have he := p.convex _ i _ (by omega) hge (p.last _ hX).1 h2
    exact hn (he.symm.trans (p.own h (Nat.zero_le _) hx))
  have hg := p.high
  have h2 := (p.tag n le_rfl).size
  have h3 : 0 < (p.Z (p.A n)).card := lt_of_lt_of_le (by unfold quota; split <;> omega) h2
  obtain ⟨y,hy⟩ := card_pos.mp h3
  obtain ⟨hy,_,hy'⟩ := p.hit n le_rfl _ hy
  exact Sweep.cross (f := p.lo) (g := p.hi) (m := i) p.onC p.next (by omega) hX (by omega) hy

lemma measured (hi : i ≤ n) (hl : 0 < p.lack i) :
    (p.active i).card+p.lack i ≤ quota k (p.A 0) (p.A i) := by
  unfold lack at *
  unfold quota
  split
  · omega
  next hn => have := p.rise hi (by omega) hn; omega

lemma small_price (hi : i ≤ n) : (p.A i).card*p.lack i ≤ (p.losses (p.A i)).card := by
  by_cases hz : 0 < p.lack i
  swap
  · rw [show p.lack i = 0 by omega,mul_zero]
    exact Nat.zero_le _
  let B := p.A i
  let Y := p.Z B
  let f := p.F B
  let M := quota k (p.A 0) B
  have hg : Group T R B Y f M := p.tag i hi
  have hsize : M ≤ Y.card := hg.size
  have he : (p.active i).card+p.lack i ≤ M := p.measured hi hz
  have hsub : Y ⊆ p.X := fun _ h => (p.hit i hi _ h).1
  have splitY : Y ⊆ p.active i ∪ p.losses B := by
    intro x hx
    by_cases h : x ∈ p.bad
    · exact mem_union_right _ (mem_filter.mpr ⟨h,p.own h hi hx⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hsub hx,h,(p.hit i hi _ hx).2⟩)
  have hbound := (card_le_card splitY).trans (card_union_le _ _)
  change B.card*p.lack i ≤ (p.losses B).card
  by_cases hb : B.card ≤ 1
  · have := Nat.mul_le_mul_right (p.lack i) hb
    rw [one_mul] at this
    omega
  have hs : ∀ x ∈ Y, ∃ z ∈ p.X, z ∉ Y ∨ f x ≠ f z := by
    intro x hx
    by_contra! hnone
    have hc1 : Y.image f ⊆ {f x} := image_subset_iff.mpr
      (fun z hz => mem_singleton.mpr (hnone z (hsub hz)).2.symm)
    have hc2 := card_le_card hc1
    rw [card_singleton] at hc2
    by_cases ht : (Y.image f).card < M
    · have := card_le_card (hg.covers ht)
      omega
    by_cases hn : B = p.A 0
    · have hk := p.high
      unfold M quota at ht
      rw [if_pos hn] at ht
      omega
    have h0 : ∃ y, y ∈ p.Z (p.A 0) ∧ y ∉ p.active i := by
      have h1 : ¬p.Z (p.A 0) ⊆ p.active i := fun hs =>
        (show (p.active i).card < k-1 by unfold lack at hz; omega).not_ge (p.initial.trans (card_le_card hs))
      obtain ⟨y,hy⟩ := sdiff_nonempty.mpr h1
      exact ⟨y,mem_sdiff.mp hy⟩
    obtain ⟨y,hy,hy'⟩ := h0
    have hY := (hnone y (p.hit _ (Nat.zero_le n) _ hy).1).1
    have hB := (mem_union.mp (splitY hY)).resolve_left hy'
    obtain ⟨hB,hB'⟩ := mem_filter.mp hB
    exact hn (hB'.symm.trans (p.own hB (Nat.zero_le _) hy))
  have hc : switches p.X Y f p.j ⊆ p.active i := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    apply mem_filter.mpr
    refine ⟨hsub hx,?_,(p.hit i hi _ hx).2⟩
    intro h
    obtain ⟨h1,h2⟩ := p.charge_bad h hi hx
    exact hn.elim (fun h => h h1) (fun h => h h2)
  have h1 := (switch_count p.onC f p.j hsub p.next hs).trans (card_le_card hc)
  have h2 := hg.surplus (by omega)
  have h3 := Nat.mul_le_mul_left B.card
    (show p.lack i+((p.active i).card-(Y.image f).card) ≤ M-(Y.image f).card by omega)
  rw [Nat.mul_add] at h3
  have h4 := Nat.mul_le_mul_right ((p.active i).card-(Y.image f).card) (show 1 ≤ B.card by omega)
  rw [one_mul] at h4
  omega

noncomputable def extras := p.bad.filter fun x => p.plate x ≠ p.A 0

lemma more : p.extras.card + (k-1) ≤ p.X.card := by
  have hsub : p.extras ∪ p.Z (p.A 0) ⊆ p.X := by
    intro x hx
    exact (mem_union.mp hx).elim (fun h => (p.is_bad.mp (mem_filter.mp h).1).1)
      (fun h => (p.hit _ (Nat.zero_le n) _ h).1)
  have hd : Disjoint p.extras (p.Z (p.A 0)) := by
    apply Finset.disjoint_left.mpr
    intro x h hx
    obtain ⟨h,hn⟩ := mem_filter.mp h
    exact hn (p.own h (Nat.zero_le n) hx)
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd] at h
  exact (Nat.add_le_add_left p.initial _).trans h

lemma price (B : Finset V) :
    2*(∑ i ∈ (range (n+1)).filter (fun i => p.A i = B), p.lack i) ≤
      2*(p.losses B).card+(p.extras.filter fun x => p.plate x = B).card := by
  let F := (range (n+1)).filter fun i => p.A i = B
  by_cases h : F.Nonempty
  swap
  · have he := not_nonempty_iff_eq_empty.mp h
    change 2*(∑ i ∈ F, p.lack i) ≤ _
    rw [he,sum_empty,mul_zero]
    exact Nat.zero_le _
  obtain ⟨i,hi,hmax⟩ := exists_max_image F p.lack h
  have h1 := sum_le_sum (s := F) hmax
  rw [sum_const,smul_eq_mul] at h1
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have h2 := p.small_price (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [he] at h2
  let a := F.min' h
  let b := F.max' h
  have ha : a ∈ F := min'_mem _ _
  have hb : b ∈ F := max'_mem _ _
  have he' := (mem_filter.mp ha).2
  have hf : F ⊆ Icc a b := fun _ h => mem_Icc.mpr ⟨min'_le _ _ h,le_max' _ _ h⟩
  have h3 := card_le_card hf
  rw [Nat.card_Icc] at h3
  have h4 := p.width a b (mem_Icc.mp (hf hb)).1 (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hb).1))
    (he'.trans (mem_filter.mp hb).2.symm)
  rw [he'] at h4
  change 2*(∑ i ∈ F, p.lack i) ≤ _
  rcases h4 with h4|⟨h4,h5,h6⟩
  · have h7 := Nat.mul_le_mul_right (p.lack i) (show F.card ≤ B.card by omega)
    omega
  have h7 := Nat.mul_le_mul_right (p.lack i) (show F.card ≤ B.card+1 by omega)
  rw [Nat.add_mul,one_mul] at h7
  have h8 := Nat.mul_le_mul_right (p.lack i) h5
  have h9 : p.losses B ⊆ p.extras.filter (fun x => p.plate x = B) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,he.symm ▸ h4⟩,he⟩
  have h10 := card_le_card h9
  omega

lemma total_price :
    2*(∑ i ∈ range (n+1), p.lack i) ≤ 2*p.bad.card+p.extras.card := by
  have h1 := sum_le_sum (s := univ) (fun B _ => p.price B)
  unfold losses at h1
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_fiberwise,sum_card_fiberwise_eq_card_filter,
      sum_card_fiberwise_eq_card_filter] at h1
  simpa using h1

noncomputable def alive (x : V) (i : ℕ) := if x ∉ p.bad ∧ p.lo x ≤ i ∧ i ≤ p.hi x then 1 else 0
noncomputable def loadAt (x : V) (i : ℕ) := p.alive x i + rises p.lo p.hi p.j x i

lemma billing (hx : x ∈ p.X) :
    (∑ i ∈ range (n+1), p.loadAt x i)+1+(if x ∈ p.bad then 1 else 0)+p.lo x ≤
      p.cost x+2+p.lo (p.j x) := by
  by_cases hb : x ∈ p.bad
  · obtain ⟨h1,h2⟩ := p.fixed hb
    have hz (i) : p.loadAt x i = 0 := by
      unfold loadAt alive rises
      simp only [hb,not_true_eq_false,false_and,if_false,zero_add]
      split <;> omega
    simp [cost,hb,hz,h1]
  have h1 : p.hi x+2 ≤ p.cost x+2+p.lo (p.j x) := by rw [cost,if_neg hb]; omega
  have h2 : p.hi (p.j x)+2 ≤ p.cost x+2+p.lo x := by rw [cost,if_neg hb]; omega
  have h3 := expense (j := p.j) (p.endpoints hx) h1 h2 n
  have h4 := sum_le_sum (s := range (n+1)) (fun i _ =>
    Nat.le_add_right (p.loadAt x i) (late n p.lo p.hi p.j x i))
  have he (i) : p.loadAt x i = visits p.lo p.hi x i + rises p.lo p.hi p.j x i := by
    simp only [loadAt,alive,visits,hb,not_false_eq_true,true_and]
  simp only [he] at h4 ⊢
  rw [if_neg hb]
  omega

lemma ledger : (k-1)*(n+2) ≤ ∑ x ∈ p.X, (p.cost x+2) ∧
    (k ≤ p.X.card → (k-1)*(n+2) < ∑ x ∈ p.X, (p.cost x+2)) := by
  have h1 (i) (_ : i ∈ range (n+1)) : k-1 ≤ (∑ x ∈ p.X, p.loadAt x i)+p.lack i := by
    unfold loadAt alive rises lack active uphill
    simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
    omega
  have h2 := sum_le_sum h1
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_comm] at h2
  have h3 := sum_le_sum (s := p.X) (fun x hx => p.billing hx)
  have him : p.X.image p.j = p.X := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun _ h => (p.next _ h).1)) (card_image_of_injOn p.inj).ge
  have h4 : ∑ x ∈ p.X, p.lo (p.j x) = ∑ x ∈ p.X, p.lo x := by rw [← sum_image p.inj,him]
  have he : p.X.filter (fun x => x ∈ p.bad) = p.bad := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(p.is_bad.mp h).1,h⟩⟩
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,h4,← sum_filter,
    he,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h3
  have h5 := p.total_price
  have h6 := p.more
  have hk := p.high
  rw [show (k-1)*(n+2) = (n+1)*(k-1)+(k-1) by ring]
  omega

include p in
lemma budgeted (hG : simple_graph_is_k_connected G k) (hr : Long R) (hb : k ≤ R.length+1)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1) :
    (k-1)*(n+2) < R.length+1 := by
  have hj (x) (hx : x ∈ p.X) : p.cost x+2 ≤ span R x (p.j x) := by
    apply span_jump hr hm (p.onC _ hx) (p.onC _ (p.next _ hx).1) (p.diff _ hx)
    by_cases hh : x ∈ p.bad
    · rw [cost,if_pos hh]
      exact Strong.short_jump p.away p.link (p.allgate hx) (p.allgate (p.next _ hx).1) (p.diff _ hx)
    exact (p.full hx hh).short
  have h2 := span_count p.onC (fun x => span R x (p.j x)) (fun _ h => (p.next _ h).2)
  by_cases hs : k ≤ p.X.card
  · exact (p.ledger.2 hs).trans_le ((sum_le_sum hj).trans h2)
  have h3 := gate_size hG hr.1 hb p.away p.live
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr
    (show ¬Strong.Gates T R ⊆ p.X from fun h => hs (h3.trans (card_le_card h)))
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  have hzR := (Strong.gate_iff.mp hz).1
  have := p.size
  have := p.high
  obtain ⟨x,hx,hmin⟩ := exists_min_image p.X (fun x => span R x z) (card_pos.mp (by omega))
  have hy := (p.next x hx).1
  have hzx : z ≠ x := fun he => hz' (he.symm ▸ hx)
  have hzy : z ≠ p.j x := fun he => hz' (he.symm ▸ hy)
  have hle : span R x z ≤ span R x (p.j x) := by
    by_contra! hlt
    exact (span_down (p.onC _ hx) (p.onC _ hy) hzR hlt).not_ge (hmin _ hy)
  have hadd := ordered_split (p.onC _ hx) (p.onC _ hy) hzR hzy hle
  apply lt_of_le_of_lt p.ledger.1
  apply lt_of_lt_of_le _ h2
  apply sum_lt_sum hj
  refine ⟨x,hx,?_⟩
  by_cases h : x ∈ p.bad
  · have h1 := span_jump hr hm (p.onC _ hx) hzR hzx.symm
      (Strong.short_jump p.away p.link (p.allgate hx) hz hzx.symm)
    have h2 := span_jump hr hm hzR (p.onC _ hy) hzy
      (Strong.short_jump p.away p.link hz (p.allgate hy) hzy)
    rw [cost,if_pos h]
    omega
  have h4 := split_cost hr hm p.link p.away (p.onC _ hx) (p.onC _ hy) hz hzx hzy (p.full hx h)
  omega

end Plan

end OP3440.Fans.Strong.Paired.Layer.Tower.Narrow

theorem op3440_narrow_position_sets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 3 ≤ k) (hG : simple_graph_is_k_connected G k)
    {w : V} (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (T : Finset V) (hT : T.Nonempty) (ht : ∀ v ∈ T, v ∉ C.support)
    (hL : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ p : G.Walk a b, p.IsPath ∧ ∀ v ∈ p.support, v ∈ T)
    (n : ℕ) (A : ℕ → Finset V) (ha : ∀ i ≤ n, A i ⊆ T)
    (hdis : ∀ i ≤ n, ∀ j ≤ n, A i = A j ∨ Disjoint (A i) (A j))
    (hconv : ∀ i j l : ℕ, i ≤ j → j ≤ l → l ≤ n → A i = A l → A i = A j)
    (hw : ∀ i j : ℕ, i ≤ j → j ≤ n → A i = A j →
      j+1 ≤ i+(A i).card ∨ (A i ≠ A 0 ∧ 2 ≤ (A i).card ∧ j ≤ i+(A i).card))
    (hd : ∀ i ≤ n, ∃ D : Finset V, D.card ≤ (if A i = A 0 then 1 else 2) ∧
      (∀ v ∈ A i, v ∉ D) ∧ ∀ a ∈ A i, ∀ b ∈ T, b ∉ A i → ∀ p : G.Walk a b, p.IsPath →
        (∀ v ∈ p.support, v ∉ C.support) → ∃ v ∈ p.support, v ∈ D)
    (hl : ∀ i ≤ n, ∀ j ≤ n, ∀ a ∈ A i, ∀ b ∈ A j, a ≠ b →
      ∃ r : G.Walk a b, r.IsPath ∧ (∀ v ∈ r.support, v ∈ T) ∧ i ≤ r.length+j) :
    (k-1)*(n+2) < C.length := open Finset OP3440.Fans.Strong.Paired.Layer.Tower.Narrow in by
  classical
  have he := SimpleGraph.Walk.length_dropLast_add_one hC.not_nil
  have h2 := OP3440.edge_max (SimpleGraph.Walk.adj_penultimate hC.not_nil) he hC.three_le_length hCmax
  have hr : OP3440.Long C.dropLast := ⟨hC.isPath_dropLast,h2⟩
  have hb := op3440_k_connected_longest_cycle_length_gt G k (by omega) hG C hC hCmax
  have ht' : ∀ v ∈ T, v ∉ C.dropLast.support := by simpa only [OP3440.mem_dl hC] using ht
  have hex : ∀ B : Finset V, ∃ X f, (∃ i ≤ n, A i = B) →
      Group T C.dropLast B X f (quota k (A 0) B) := by
    intro B
    by_cases hi : ∃ i ≤ n, A i = B
    · obtain ⟨i,hi,rfl⟩ := hi
      have hne : (A i).Nonempty := Finset.card_pos.mp (by have := hw i i le_rfl hi rfl; omega)
      obtain ⟨D,hD,h1,hsep⟩ := hd _ hi
      obtain ⟨X,f,hf⟩ := group hG hr.1 (by omega) ht' (m := quota k (A 0) (A i)) (D := D)
        (by unfold quota; split_ifs at * <;> omega) (ha _ hi) hne h1
        (by simpa only [OP3440.mem_dl hC] using hsep)
      exact ⟨X,f,fun _ => hf⟩
    exact ⟨∅,id,fun h => (hi h).elim⟩
  choose Z F hZ using hex
  have hz (i) (hi : i ≤ n) := hZ (A i) ⟨i,hi,rfl⟩
  let I := fun x => (range (n+1)).filter fun i => x ∈ Z (A i)
  let X := univ.filter fun x => (I x).Nonempty
  have hx (x) (h : x ∈ X) : (I x).Nonempty := (mem_filter.mp h).2
  have hI (i) (x) : i ∈ I x ↔ i ≤ n ∧ x ∈ Z (A i) := by simp [I]
  have hX : ∀ x ∈ X, x ∈ C.dropLast.support := by
    intro x h
    obtain ⟨i,hi⟩ := hx x h
    obtain ⟨hi,hi'⟩ := (hI _ _).mp hi
    exact (OP3440.Fans.Strong.Paired.Layer.gate_iff.mp ((hz _ hi).sub hi')).1
  have hex : ∀ x, ∃ f g, x ∈ X → f ∈ I x ∧ g ∈ I x ∧ ∀ i ∈ I x, f ≤ i ∧ i ≤ g := by
    intro x
    by_cases h : x ∈ X
    · exact ⟨_,_,fun _ => ⟨min'_mem _ (hx x h),max'_mem _ (hx x h),
        fun _ hi => ⟨min'_le _ _ hi,le_max' _ _ hi⟩⟩⟩
    exact ⟨0,0,fun he => (h he).elim⟩
  choose f g hf using hex
  have hit (i) (hi : i ≤ n) (x) (h : x ∈ Z (A i)) : x ∈ X ∧ f x ≤ i ∧ i ≤ g x := by
    have hh := (hI i x).mpr ⟨hi,h⟩
    have h1 : x ∈ X := mem_filter.mpr ⟨mem_univ _,i,hh⟩
    exact ⟨h1,(hf _ h1).2.2 i hh⟩
  have h0 : k-1 ≤ (Z (A 0)).card := by simpa [quota] using (hz 0 (Nat.zero_le _)).size
  have hs : Z (A 0) ⊆ X := fun _ h => (hit 0 (Nat.zero_le _) _ h).1
  obtain ⟨j,hj,hj',hinj⟩ := OP3440.Fans.Strong.Paired.next_map hX
    ((show 2 ≤ k-1 by omega).trans (h0.trans (card_le_card hs)))
  have hl' : OP3440.Fans.Strong.Linked G T 0 := by
    intro a ha b hb hn
    obtain ⟨p,hp,hp'⟩ := hL _ ha _ hb hn
    exact ⟨p,hp,hp',Nat.zero_le _⟩
  let p : Plan T C.dropLast k n := ⟨hk,ht',hl',hT,A,ha,hdis,hconv,hw,hl,Z,F,hz,
    X,f,g,(fun _ h => (hI _ _).mp (hf _ h).1),(fun _ h => (hI _ _).mp (hf _ h).2.1),
    hit,hX,j,hj,hj',hinj⟩
  rw [← he]
  exact p.budgeted hG hr (by omega) (fun x Q h => (hCmax x Q h).trans_eq he.symm)
