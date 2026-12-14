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
import AFTD.Kb.Tcs.Op3440IntervalCircumference
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Support

/-!
# op3440_variable_fan_circumference

Topic: graphs   Node: 54f96524fc1a

Provenance: helper lemma. For OP-3440, arXiv:2612.14683, Conjecture 1. Extend the exterior fan argument of op3440_external_path_circumference by charging both ends of a position interval. Compare arXiv:2611.07145, Lemma 7.

Let G be a finite simple k-connected graph with k≥3, C a longest cycle and Q a simple path disjoint from C with first vertex a and final vertex b. Let M be a nonnegative integer function on vertices. From each vertex u of Q there are M(u) simple paths to C meeting Q only at u, meeting C only at their last vertex and pairwise disjoint apart from u for that fixed u. Assume M(a)≥k−1 and all M(u) on Q are at least k−3. Assume either that they are all at least k−2 or that M(b)≥k−1. Then the length of C strictly exceeds (k−1) times the length of Q plus two inside the product, that is (k−1)(length(Q)+2).
-/

namespace OP3440.Fans.Strong.Paired.Sweep
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {R : G.Walk c d} {C : G.Walk c c} {P : G.Walk a b}
  {k n m i : ℕ} {X Y T : Finset V} {f g : V → ℕ} {j : V → V}


def Via (T : Finset V) (R : G.Walk c d) (x y : V) (n : ℕ) :=
  ∃ p : G.Walk x y, p.IsPath ∧ n+2 ≤ p.length ∧
    (∀ v ∈ p.support, v ∈ R.support → v = x ∨ v = y) ∧ ∃ v ∈ p.support, v ∈ T

lemma Via.rev (h : Via T R x y n) : Via T R y x n := by
  obtain ⟨p,hp,hl,hh,v,hv,hv'⟩ := h
  exact ⟨p.reverse,hp.reverse,by simpa using hl,fun _ hv hw => (hh _ (by simpa using hv) hw).symm,
    v,by simpa using hv,hv'⟩

lemma Via.short (h : Via T R x y n) : Jump R x y n := by
  obtain ⟨p,hp,hl,hh,_⟩ := h
  exact ⟨p,hp,hl,hh⟩

lemma on_path (h : P.IsPath) : Linked G P.support.toFinset 0 := by
  intro u hu v hv _
  obtain ⟨q,hq,hs,-⟩ := part_dist h (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv)
  exact ⟨q,hq,fun _ h => List.mem_toFinset.mpr (hs h),Nat.zero_le _⟩

lemma meet (h : Linked G T 0) (hs : ∀ w ∈ T, w ∉ R.support)
    (hz : z ∈ Gates T R) {p : G.Walk x y}
    (hx : z ≠ x) (hy : z ≠ y)
    (hw : ∀ v ∈ p.support, v ∈ R.support → v = x ∨ v = y)
    (hu : u ∈ p.support) (hu' : u ∈ T) :
    ∃ v ∈ p.support, ∃ q : G.Walk z v, q.IsPath ∧ 1 ≤ q.length ∧ v ∉ R.support ∧
      (∀ w ∈ q.support, w ∈ p.support → w = v) ∧ ∀ w ∈ q.support, w ∈ R.support → w = z := by
  obtain ⟨hz,a,l,ha,hl⟩ := gate_iff.mp hz
  have hex : ∃ q : G.Walk a u, ∀ v ∈ q.support, v ∈ T := by
    by_cases hn : a = u
    · subst a
      exact ⟨.nil,by simpa using hu'⟩
    obtain ⟨q,_,hq,_⟩ := h _ ha _ hu' hn
    exact ⟨q,hq⟩
  obtain ⟨q,hq⟩ := hex
  let t := l.reverse.append q
  have ht : ∀ v ∈ t.support, v ∈ R.support → v = z := by
    intro v hv hv'
    simp only [t,mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    exact hl _ (hv.resolve_right (fun h => hs _ (hq _ h) hv')) hv'
  obtain ⟨v,hv,r,s,e,hr⟩ := prefix_hit (p := t) {v | v ∈ p.support}
    ⟨_,t.end_mem_support,hu⟩
  have hi : ∀ w ∈ r.bypass.support, w ∈ R.support → w = z := by
    intro w h
    exact ht _ (by rw [e]; exact support_subset_support_append_left _ _ (r.support_bypass_subset_support h))
  have hn : v ≠ z := by
    intro h1
    exact (hw z (h1 ▸ hv) hz).elim hx hy
  have hn' : 1 ≤ r.bypass.length := by
    by_contra! h0
    exact hn (eq_of_length_eq_zero (p := r.bypass) (by omega)).symm
  exact ⟨v,hv,r.bypass,r.bypass_isPath,hn',fun h => hn (hi v r.bypass.end_mem_support h),
    fun _ h => hr _ (r.support_bypass_subset_support h),hi⟩

lemma half {l : G.Walk x v} {r : G.Walk v y} (h : (l.append r).IsPath)
    (hw : ∀ u ∈ (l.append r).support, u ∈ R.support → u = x ∨ u = y)
    (hx : x ∈ R.support) (hv : v ∉ R.support)
    {q : G.Walk z v} (hq : q.IsPath) (hq' : 1 ≤ q.length)
    (hi : ∀ w ∈ q.support, w ∈ (l.append r).support → w = v)
    (hj : ∀ w ∈ q.support, w ∈ R.support → w = z) :
    Jump R x z (l.length+q.length-2) ∧ 2 ≤ l.length+q.length := by
  have hl : 1 ≤ l.length := by
    by_contra! hn
    exact hv ((eq_of_length_eq_zero (p := l) (by omega)) ▸ hx)
  refine ⟨⟨l.append q.reverse,?_,by rw [length_append,length_reverse]; omega,?_⟩,by omega⟩
  · apply join h.of_append_left hq.reverse
    intro w hw h
    exact hi _ (by simpa using h) (support_subset_support_append_left _ _ hw)
  intro w hw' h'
  rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hw'
  rcases hw' with hw'|hw'
  · left
    have hn : w ≠ v := fun he => hv (he ▸ h')
    exact (hw _ (support_subset_support_append_left _ _ hw') h').resolve_right
      (fun he => h.ne_of_mem_support_of_append hn hw' (he.symm ▸ r.end_mem_support) rfl)
  exact .inr (hj _ hw' h')

lemma split_cost (hr : Long R)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (h : Linked G T 0) (hs : ∀ w ∈ T, w ∉ R.support)
    (hx : x ∈ R.support) (hy : y ∈ R.support) (hz : z ∈ Gates T R)
    (hzx : z ≠ x) (hzy : z ≠ y) (hp : Via T R x y n) :
    n+4 ≤ span R x z + span R z y := by
  obtain ⟨p,hp,hL,hw,u,hu,hu'⟩ := hp
  obtain ⟨v,hv,q,hq,hq',hv',hi,hj⟩ := meet h hs hz hzx hzy hw hu hu'
  obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp hv
  obtain ⟨h1,h1'⟩ := half hp hw hx hv' hq hq' hi hj
  have hp' : (r.reverse.append l.reverse).IsPath := by simpa only [reverse_append] using hp.reverse
  have he (w) : w ∈ (r.reverse.append l.reverse).support ↔ w ∈ (l.append r).support := by
    rw [← reverse_append,support_reverse,List.mem_reverse]
  obtain ⟨h2,h2'⟩ := half hp' (fun w h h' => (hw w ((he w).mp h) h').symm) hy hv' hq hq'
    (fun w h h' => hi w h ((he w).mp h')) hj
  have hz' := (gate_iff.mp hz).1
  have h1s := span_jump hr hm hx hz' hzx.symm h1
  have h2s := span_jump hr hm hz' hy hzy h2.rev
  rw [length_reverse] at h2s h2'
  rw [length_append] at hL
  omega

lemma same_via (hu : u ∈ P.support) (hr : u ∉ R.support)
    (F : Family P R u m) (i j : Fin m) (hne : i ≠ j) :
    Via P.support.toFinset R (F.leg i).tip (F.leg j).tip 0 := by
  have h1 := (F.leg i).clean hu hr
  have h2 := (F.leg j).clean hu hr
  refine ⟨(F.leg i).walk.reverse.append (F.leg j).walk,?_,?_,?_,?_⟩
  · apply join h1.1.reverse h2.1
    intro v hv hw
    rw [support_reverse,List.mem_reverse] at hv
    by_contra hn
    exact F.sep _ _ hne ((List.mem_cons.mp hv).resolve_left hn)
      ((List.mem_cons.mp hw).resolve_left hn)
  · simp only [length_append,length_reverse,Arm.walk,length_cons]
    omega
  · intro v hv hw
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    exact hv.imp (fun h => h1.2.2 _ h hw) (fun h => h2.2.2 _ h hw)
  · exact ⟨u,support_subset_support_append_right _ _ (start_mem_support _),List.mem_toFinset.mpr hu⟩

lemma diff_via (h : P.IsPath) (hs : ∀ v ∈ P.support, v ∉ R.support)
    (hu : u ∈ P.support) (hv : v ∈ P.support) (hx : x ∈ R.support) (hy : y ∈ R.support)
    {p : G.Walk u x} {q : G.Walk v y}
    (hp : Clean P R p) (hq : Clean P R q) (hd : p.support.Disjoint q.support) :
    Via P.support.toFinset R x y (Rect.dist P u v) := by
  obtain ⟨s,hs',hm,hl⟩ := part_dist h hu hv
  have h1 := join hp.1.reverse hs' (fun _ hv hw => hp.2.1 _ (by simpa using hv) (hm hw))
  refine ⟨(p.reverse.append s).append q,?_,?_,?_,?_⟩
  · apply join h1 hq.1
    intro z hz hw
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hz
    exact hq.2.1 _ hw (hm (hz.resolve_left (fun h => hd h hw)))
  · have h2 : p.length ≠ 0 := fun he => hs u hu ((eq_of_length_eq_zero (p := p) he).symm ▸ hx)
    have h3 : q.length ≠ 0 := fun he => hs v hv ((eq_of_length_eq_zero (p := q) he).symm ▸ hy)
    rw [length_append,length_append,length_reverse]
    omega
  · intro z hz hw
    rw [mem_support_append_iff,mem_support_append_iff,support_reverse,List.mem_reverse] at hz
    exact hz.imp (fun h => hp.2.2 _ (h.resolve_right (fun h => hs _ (hm h) hw)) hw)
      (fun h => hq.2.2 _ h hw)
  · exact ⟨v,support_subset_support_append_right _ _ q.start_mem_support,List.mem_toFinset.mpr hv⟩

lemma opt_via [Fintype V] (h : P.IsPath) (hs : ∀ v ∈ P.support, v ∉ R.support)
    (hu : u ∈ P.support) (hv : v ∈ P.support) (hn : u ≠ v)
    (p : Arm P R u) (F : Family P R v m) (hf : Optimal F)
    (j : Fin m) (hlt : pos R p.tip < pos R (F.leg j).tip) :
    Via P.support.toFinset R p.tip (F.leg j).tip (Rect.dist P u v) := by
  letI : Nonempty V := ⟨u⟩
  obtain ⟨u',hu',x,hx,v',hv',y,hy,L,M,hL,hM,hi,hw,hd⟩ :=
    two_disjoint_paths_of_avoids_one G _ _ _ (unblock hu hv hn p F hf j hlt)
  have hne : u' ≠ v' := by rintro rfl; exact hd L.start_mem_support M.start_mem_support
  have hne' : x ≠ y := by rintro rfl; exact hd L.end_mem_support M.end_mem_support
  have h1 : u' ∈ P.support := (pair_mem hu').elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv)
  have h2 : v' ∈ P.support := (pair_mem hv').elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv)
  have h3 : x ∈ R.support := (pair_mem hx).elim (fun e => e.symm ▸ p.endpt) (fun e => e.symm ▸ (F.leg j).endpt)
  have h4 : y ∈ R.support := (pair_mem hy).elim (fun e => e.symm ▸ p.endpt) (fun e => e.symm ▸ (F.leg j).endpt)
  have hh := diff_via h hs h1 h2 h3 h4 (clean_inside hs h1 h3 hL hi)
    (clean_inside hs h2 h4 hM hw) hd
  have hdist : Rect.dist P u' v' = Rect.dist P u v := by
    rcases pair_order hu' hv' hne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · unfold Rect.dist; omega
  rw [hdist] at hh
  rcases pair_order hx hy hne' with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1,h2] at hh; exact hh
  · rw [h1,h2] at hh; exact hh.rev

lemma ordered_split (hx : x ∈ R.support) (hy : y ∈ R.support) (hz : z ∈ R.support)
    (hne : z ≠ y) (hle : span R x z ≤ span R x y) :
    span R x y = span R x z + span R z y := by
  have := pos_lt _ hx
  have := pos_lt _ hy
  have := pos_lt _ hz
  have hh : pos R z ≠ pos R y := fun e => hne (idx hz hy e)
  unfold span at *
  split_ifs at * <;> omega

lemma via_measure [Fintype V] (hG : simple_graph_is_k_connected G k) (hk : 3 ≤ k)
    (hr : Long R) (hb : k ≤ R.length+1)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (h : Linked G T 0) (hT : T.Nonempty) (hs : ∀ w ∈ T, w ∉ R.support)
    (hX : ∀ x ∈ X, x ∈ R.support)
    (hlo : ∀ x ∈ X, f x ≤ g x) (h0 : k-1 ≤ (X.filter (fun x => f x = 0)).card)
    (hn : ∃ y ∈ X, g y = n)
    (hc : ∀ i ≤ n, k-3 ≤ (X.filter (fun x => f x ≤ i ∧ i ≤ g x)).card)
    (heither : (∀ i ≤ n, k-2 ≤ (X.filter (fun x => f x ≤ i ∧ i ≤ g x)).card) ∨
      k-1 ≤ (X.filter (fun x => g x = n)).card)
    (hv : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Via T R x y (g x-f y)) :
    (k-1)*(n+2) < R.length+1 := by
  have hsize := h0.trans (card_filter_le _ _)
  obtain ⟨j,hj,he,hi⟩ := next_map hX (by omega)
  let l := fun x => max (g x - f (j x) + 2) (g (j x) - f x + 2)
  have hl (x) (hx : x ∈ X) : l x ≤ span R x (j x) := by
    have hy := (hj x hx).1
    exact max_le (span_jump hr hm (hX _ hx) (hX _ hy) (he x hx) (hv _ hx _ hy (he x hx)).short)
      (span_jump hr hm (hX _ hx) (hX _ hy) (he x hx) (hv _ hy _ hx (he x hx).symm).short.rev)
  have h1 := budget hX hlo h0 hn hc heither hj hi l (by intro x hx; unfold l; omega)
  have h2 := span_count hX (fun x => span R x (j x)) (fun _ hx => (hj _ hx).2)
  rw [show (k-1)*(n+2) = (n+1)*(k-1)+(k-1) by ring]
  by_cases hm' : k ≤ X.card
  · have h3 := sum_le_sum hl
    omega
  have h3 := gate_size hG hr.1 hb hs hT
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr
    (show ¬Gates T R ⊆ X from fun h => hm' (h3.trans (card_le_card h)))
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  have hzR := (gate_iff.mp hz).1
  obtain ⟨x,hx,hmin⟩ := exists_min_image X (fun x => span R x z) (card_pos.mp (by omega))
  have hy := (hj x hx).1
  have hzx : z ≠ x := fun he => hz' (he.symm ▸ hx)
  have hzy : z ≠ j x := fun he => hz' (he.symm ▸ hy)
  have hle : span R x z ≤ span R x (j x) := by
    by_contra! hlt
    exact (span_down (hX _ hx) (hX _ hy) hzR hlt).not_ge (hmin _ hy)
  have hadd := ordered_split (hX _ hx) (hX _ hy) hzR hzy hle
  have h4 := split_cost hr hm h hs (hX _ hx) (hX _ hy) hz hzx hzy (hv _ hx _ hy (he _ hx))
  have h5 := split_cost hr hm h hs (hX _ hx) (hX _ hy) hz hzx hzy (hv _ hy _ hx (he _ hx).symm).rev
  have h6 := sum_lt_sum hl ⟨x,hx,by unfold l; omega⟩
  omega

variable {M : V → ℕ}

lemma selected [Fintype V] (h : P.IsPath) (hs : ∀ v ∈ P.support, v ∉ R.support)
    (F : ∀ u, u ∈ P.support → Family P R u (M u)) (hf : ∀ u hu, Optimal (F u hu))
    (hu : u ∈ P.support) (hv : v ∈ P.support) (i : Fin (M u)) (j : Fin (M v))
    (hne : ((F u hu).leg i).tip ≠ ((F v hv).leg j).tip) :
    Via P.support.toFinset R ((F u hu).leg i).tip ((F v hv).leg j).tip (Rect.dist P u v) := by
  by_cases he : u = v
  · subst v
    have hn : i ≠ j := by rintro rfl; exact hne rfl
    simpa [Rect.dist] using same_via hu (hs u hu) (F u hu) i j hn
  have hne' : pos R ((F u hu).leg i).tip ≠ pos R ((F v hv).leg j).tip :=
    fun e => hne (idx ((F u hu).leg i).endpt ((F v hv).leg j).endpt e)
  rcases lt_or_gt_of_ne hne' with hl|hl
  · exact opt_via h hs hu hv he _ _ (hf _ _) j hl
  rw [show Rect.dist P u v = Rect.dist P v u by unfold Rect.dist; omega]
  exact (opt_via h hs hv hu (Ne.symm he) _ _ (hf _ _) i hl).rev

lemma Via.weaken (h : Via T R x y n) (hle : m ≤ n) : Via T R x y m := by
  obtain ⟨p,hp,hl,hh⟩ := h
  exact ⟨p,hp,by omega,hh⟩

lemma fan_measure [Fintype V] (hG : simple_graph_is_k_connected G k) (hk : 3 ≤ k)
    (hr : Long R) (hb : k ≤ R.length+1)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (h : P.IsPath) (hs : ∀ w ∈ P.support, w ∉ R.support)
    (ha : k-1 ≤ M a) (hu : ∀ u ∈ P.support, k-3 ≤ M u)
    (heither : (∀ u ∈ P.support, k-2 ≤ M u) ∨ k-1 ≤ M b)
    (hfam : ∀ u ∈ P.support, Nonempty (Family P R u (M u))) :
    (k-1)*(P.length+2) < R.length+1 := by
  classical
  choose F hf using fun u (hu : u ∈ P.support) => optimal_exists (hfam u hu)
  let A := fun x => univ.filter fun u => ∃ (h : u ∈ P.support) (i : Fin (M u)), ((F u h).leg i).tip = x
  let X := univ.filter fun x => (A x).Nonempty
  have hX (x) (hx : x ∈ X) : x ∈ R.support := by
    obtain ⟨u,hu⟩ := (mem_filter.mp hx).2
    obtain ⟨h,i,rfl⟩ := (mem_filter.mp hu).2
    exact ((F u h).leg i).endpt
  have hh : ∀ x, ∃ f g : V, x ∈ X → f ∈ A x ∧ g ∈ A x ∧
      ∀ u ∈ A x, pos P f ≤ pos P u ∧ pos P u ≤ pos P g := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨f,hf,hf'⟩ := exists_min_image (A x) (pos P) (mem_filter.mp hx).2
      obtain ⟨g,hg,hg'⟩ := exists_max_image (A x) (pos P) (mem_filter.mp hx).2
      exact ⟨f,g,fun _ => ⟨hf,hg,fun u h => ⟨hf' _ h,hg' _ h⟩⟩⟩
    exact ⟨a,b,fun h => (hx h).elim⟩
  choose p q hp using hh
  let f := fun x => pos P (p x)
  let g := fun x => pos P (q x)
  have hit (u) (h : u ∈ P.support) :
      M u ≤ (X.filter fun x => f x ≤ pos P u ∧ pos P u ≤ g x).card := by
    let L := fun i => ((F u h).leg i).tip
    have hsub : univ.image L ⊆ X.filter fun x => f x ≤ pos P u ∧ pos P u ≤ g x := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      have hA : u ∈ A (L i) := mem_filter.mpr ⟨mem_univ _,h,i,rfl⟩
      have hx : L i ∈ X := mem_filter.mpr ⟨mem_univ _,u,hA⟩
      exact mem_filter.mpr ⟨hx,(hp _ hx).2.2 _ hA⟩
    have ht := card_le_card hsub
    rw [card_image_of_injective _ (show Function.Injective L from (F u h).inj),
      card_univ,Fintype.card_fin] at ht
    exact ht
  apply via_measure hG hk hr hb hm (on_path h) ⟨_,List.mem_toFinset.mpr P.start_mem_support⟩
    (fun _ h => hs _ (List.mem_toFinset.mp h)) hX (f := f) (g := g)
  · exact fun x hx => ((hp _ hx).2.2 _ (hp _ hx).1).2
  · have ht := ha.trans (hit a P.start_mem_support)
    simpa only [pos_first,Nat.zero_le,and_true,Nat.le_zero] using ht
  · have hb : k-2 ≤ M b := heither.elim (fun h => h _ P.end_mem_support) (fun h => by omega)
    have ht := hb.trans (hit b P.end_mem_support)
    obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (show 0 < k-2 by omega) ht)
    obtain ⟨hy,_,hy'⟩ := mem_filter.mp hy
    obtain ⟨h1,-⟩ := (mem_filter.mp (hp y hy).2.1).2
    have h2 := pos_lt P h1
    rw [pos_last h] at hy'
    exact ⟨y,hy,le_antisymm (Nat.le_of_lt_succ h2) hy'⟩
  · intro i hi
    have ht := (hu _ (P.getVert_mem_support i)).trans (hit _ (P.getVert_mem_support i))
    rwa [pos_get h,min_eq_left hi] at ht
  · rcases heither with h1|h1
    · left
      intro i hi
      have ht := (h1 _ (P.getVert_mem_support i)).trans (hit _ (P.getVert_mem_support i))
      rwa [pos_get h,min_eq_left hi] at ht
    right
    apply (h1.trans (hit b P.end_mem_support)).trans
    apply card_le_card
    intro x hx
    obtain ⟨hx,_,hx'⟩ := mem_filter.mp hx
    obtain ⟨h2,-⟩ := (mem_filter.mp (hp x hx).2.1).2
    have h3 := pos_lt P h2
    rw [pos_last h] at hx'
    exact mem_filter.mpr ⟨hx,le_antisymm (Nat.le_of_lt_succ h3) hx'⟩
  intro x hx y hy hne
  obtain ⟨h1,i,hi⟩ := (mem_filter.mp (hp x hx).2.1).2
  obtain ⟨h2,j,hj⟩ := (mem_filter.mp (hp y hy).1).2
  have hn : ((F _ h1).leg i).tip ≠ ((F _ h2).leg j).tip := by rw [hi,hj]; exact hne
  have h3 := selected h hs F hf h1 h2 i j hn
  rw [hi,hj] at h3
  apply h3.weaken
  unfold Rect.dist g f
  omega

end OP3440.Fans.Strong.Paired.Sweep

open OP3440.Fans in
theorem op3440_variable_fan_circumference {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 3 ≤ k) (hG : simple_graph_is_k_connected G k)
    {w a b : V} (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (Q : G.Walk a b) (hQ : Q.IsPath) (hs : ∀ u ∈ Q.support, u ∉ C.support)
    (M : V → ℕ) (ha : k-1 ≤ M a) (hu : ∀ u ∈ Q.support, k-3 ≤ M u)
    (heither : (∀ u ∈ Q.support, k-2 ≤ M u) ∨ k-1 ≤ M b)
    (hfam : ∀ u ∈ Q.support, Nonempty (Family Q C.dropLast u (M u))) :
    (k-1)*(Q.length+2) < C.length := by
  have he := SimpleGraph.Walk.length_dropLast_add_one hC.not_nil
  have h2 := OP3440.edge_max (SimpleGraph.Walk.adj_penultimate hC.not_nil) he hC.three_le_length hCmax
  have hr : OP3440.Long C.dropLast := ⟨hC.isPath_dropLast,h2⟩
  have hb := op3440_k_connected_longest_cycle_length_gt G k (by omega) hG C hC hCmax
  rw [← he]
  exact Strong.Paired.Sweep.fan_measure (M := M)
    hG hk hr (by omega) (fun x Q h => (hCmax x Q h).trans_eq he.symm) hQ
    (by simpa only [OP3440.mem_dl hC] using hs) ha hu heither hfam
