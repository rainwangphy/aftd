import AFTD.Prelude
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
import AFTD.Kb.Tcs.G

/-!
# op3440_two_exterior_sets_circumference

Topic: graphs   Node: 4f6ee646313e

Provenance: original. Related work: Original partial result for OP-3440, arXiv:2612.14683, Conjecture 1. Extends the exterior-set counting argument in op3440_exterior_set_circumference to two separated sets. Compare the single-component attachment estimates in arXiv:2606.03696, Lemma 3.3.

In a finite simple k-connected graph with k ≥ 2, let C be any longest simple cycle. Let D be any set with |D|+2 ≤ k, and T,U sets outside both D and C. All edges from each of T and U to its complement end in D or on C. For nonnegative integers s,t suppose |T| ≥ s+1 and |U| ≥ t+1. Each pair of distinct vertices of T, respectively U, can be joined by a simple path inside the same set of at least s, respectively t, edges. Suppose every x in T and y in U can be joined by a simple path of at least s+t+2 edges avoiding the vertices of C, possibly through D. Then C has length at least (k−|D|)(s+t+4).
-/

namespace OP3440.Fans.Strong.Paired
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {m n k s t : ℕ} {T U A B D S : Finset V}


structure Side (R : G.Walk c d) (T D : Finset V) : Prop where
  away : ∀ v ∈ T, v ∉ R.support
  outside : ∀ v ∈ T, v ∉ D
  exits : ∀ v ∈ T, ∀ w, G.Adj v w → w ∈ T ∨ w ∈ R.support ∨ w ∈ D

noncomputable def Ends (T : Finset V) (R : G.Walk c d) : Finset V := by
  classical
  exact R.support.toFinset.filter (fun x => ∃ a ∈ T, G.Adj a x)

lemma ends_iff : x ∈ Ends T R ↔ x ∈ R.support ∧ ∃ a ∈ T, G.Adj a x := by
  classical
  simp only [Ends,mem_filter,List.mem_toFinset]

lemma select (T : Finset V) (R : G.Walk c d) :
    ∃ f : V → V, (∀ x ∈ Ends T R, ∀ v ∈ T, G.Adj v x → f x = v ∨ f x = x) ∧
    ∀ x ∈ Ends T R, ∀ y ∈ Ends T R, f x ≠ f y →
      ∃ u ∈ T, ∃ v ∈ T, G.Adj u x ∧ G.Adj v y ∧ u ≠ v := by
  classical
  let Only := fun x v => ∀ u ∈ T, G.Adj u x → u = v
  let f := fun x => if h : ∃ v, Only x v then Classical.choose h else x
  have hu : ∀ x ∈ Ends T R, ∀ u, Only x u → f x = u := by
    intro x hx u h
    obtain ⟨_,v,hv,e⟩ := ends_iff.mp hx
    have he : ∃ v, Only x v := ⟨_,h⟩
    rw [show f x = Classical.choose he by exact dif_pos he]
    exact (Classical.choose_spec he v hv e).symm.trans (h v hv e)
  refine ⟨f,?_,?_⟩
  · intro x _ v hv e
    unfold f
    split
    next h => exact .inl (Classical.choose_spec h v hv e).symm
    next => exact .inr rfl
  intro x hx y hy hn
  by_contra! hh
  obtain ⟨_,u,h1,e1⟩ := ends_iff.mp hx
  obtain ⟨_,v,h2,e2⟩ := ends_iff.mp hy
  have h3 := hh u h1 v h2 e1 e2
  exact hn ((hu x hx v (fun w hw e => hh w hw v h2 e e2)).trans
    (h3.symm.trans (hu y hy u (fun w hw e => (hh u h1 w hw e1 e).symm)).symm))

omit [DecidableEq V] in
lemma stays {J : Finset V} (h : ∀ v ∈ T, v ∉ J → ∀ w, G.Adj v w → w ∉ J → w ∈ T)
    (p : G.Walk a b) (ha : a ∈ T) (hp : ∀ v ∈ p.support, v ∉ J) : b ∈ T := by
  induction p with
  | nil => exact ha
  | cons e p ih =>
    exact ih (h _ ha (hp _ (start_mem_support _)) _ e
      (hp _ (List.mem_cons_of_mem _ p.start_mem_support)))
      (fun _ hv => hp _ (List.mem_cons_of_mem _ hv))

variable [Fintype V]

lemma protects (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (h : Side R T D) {J : Finset V} (hj : J.card < k-D.card)
    (hc : ∀ x ∈ Ends T R, ∀ v ∈ T, G.Adj v x → v ∈ J ∨ x ∈ J) : T ⊆ J := by
  have hd : (D ∪ J).card < k := (card_union_le _ _).trans_lt (by omega)
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ R.support, y ∉ D ∪ J := by
    by_contra! hh
    have ht := card_le_card (show R.support.toFinset ⊆ D ∪ J from
      fun _ h => hh _ (List.mem_toFinset.mp h))
    rw [List.toFinset_card_of_nodup hr.support_nodup,length_support] at ht
    omega
  intro a ha
  by_contra hn
  obtain ⟨p,hp⟩ := within_cut hG hd a (fun h' => (mem_union.mp h').elim (h.outside _ ha) hn) y hy'
  refine h.away y ?_ hy
  refine stays (J := D ∪ J) ?_ p ha hp
  intro v hv hv' w e hw
  rcases h.exits _ hv _ e with h'|h'|h'
  · exact h'
  · rcases hc w (ends_iff.mpr ⟨h',v,hv,e⟩) _ hv e with he|he
    · exact (hv' (mem_union_right _ he)).elim
    exact (hw (mem_union_right _ he)).elim
  exact (hw (mem_union_left _ h')).elim

lemma full_cover (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (h : Side R T D) {f : V → V}
    (hf : ∀ x ∈ Ends T R, ∀ v ∈ T, G.Adj v x → f x = v ∨ f x = x)
    (hb : ((Ends T R).image f).card < k-D.card) : T ⊆ (Ends T R).image f := by
  apply protects hG hr hk h hb
  intro x hx v hv e
  have h1 := mem_image_of_mem f hx
  rcases hf _ hx _ hv e with he|he
  · exact .inl (he ▸ h1)
  exact .inr (he ▸ h1)

lemma count_extra (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (h : Side R T D) {f : V → V}
    (hf : ∀ x ∈ Ends T R, ∀ v ∈ T, G.Adj v x → f x = v ∨ f x = x)
    (hb : ((Ends T R).image f).card < k-D.card) :
    ((Ends T R).image f).card + T.card*(k-D.card-((Ends T R).image f).card) ≤ (Ends T R).card := by
  classical
  let A := Ends T R
  let B := A.image f
  have htb : T ⊆ B := by
    exact full_cover hG hr hk h hf hb
  let F := fun v => A.filter (fun x => f x = v)
  have hbig : ∀ v ∈ B, 1 + (if v ∈ T then k-D.card-B.card else 0) ≤ (F v).card := by
    intro v hv
    by_cases hvT : v ∈ T
    · let J := (B.erase v) ∪ F v
      have hd : k-D.card ≤ J.card := by
        by_contra! hlt
        have h1 : T ⊆ J := by
          apply protects hG hr hk h hlt
          intro x hx a ha e
          by_cases he : f x = v
          · exact .inr (mem_union_right _ (mem_filter.mpr ⟨hx,he⟩))
          have hh : f x ∈ J := mem_union_left _ (mem_erase.mpr ⟨he,mem_image_of_mem _ hx⟩)
          rcases hf _ hx _ ha e with eq|eq
          · exact .inl (eq ▸ hh)
          exact .inr (eq ▸ hh)
        have h2 := (mem_union.mp (h1 hvT)).resolve_left (notMem_erase _ _)
        exact h.away _ hvT (ends_iff.mp (mem_filter.mp h2).1).1
      rw [if_pos hvT]
      have h1 := hd.trans (card_union_le _ _)
      have h2 := card_erase_add_one hv
      change B.card < k-D.card at hb
      omega
    rw [if_neg hvT,add_zero]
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


end OP3440.Fans.Strong.Paired

namespace OP3440.Fans.Strong.Paired
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {m n k s t : ℕ} {T U A B D S : Finset V}


lemma direct_jump {p : G.Walk a b} (hp : p.IsPath)
    (h0 : ∀ v ∈ p.support, v ∉ R.support) (hn : x ≠ y)
    (hx : x ∈ R.support) (hy : y ∈ R.support) (ex : G.Adj a x) (ey : G.Adj b y)
    (hs : s ≤ p.length) : Jump R x y s := by
  have h1 := (cons_isPath_iff ex.symm p).mpr ⟨hp,fun h => h0 _ h hx⟩
  have h2 := (cons_isPath_iff ey.symm (cons ex.symm p).reverse).mpr ⟨h1.reverse,by
    simp only [support_reverse,List.mem_reverse,support_cons,List.mem_cons]
    exact fun h => h0 _ (h.resolve_left hn.symm) hy⟩
  apply Jump.rev
  refine ⟨_,h2,by simp; omega,?_⟩
  intro w hw h
  simp only [support_cons,List.mem_cons,support_reverse,List.mem_reverse] at hw
  exact hw.imp_right fun h' => h'.resolve_right (fun h' => h0 _ h' h)

lemma widths (hA : ∀ x ∈ A, x ∈ R.support) (hn : 2 ≤ R.length+1)
    (hshort : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 ≤ span R x y) (f : V → V)
    (hb : 2 ≤ (A.image f).card)
    (hlong : ∀ x ∈ A, ∀ y ∈ A, f x ≠ f y → s+2 ≤ span R x y) :
    ∃ l : V → ℕ, (∀ x ∈ A, l x ≤ s+2) ∧
      (∀ x ∈ A, ∀ y ∈ A, l x ≤ span R x y) ∧
      2*A.card + (A.image f).card*s ≤ ∑ x ∈ A, l x := by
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
  refine ⟨l,fun x _ => by unfold l; split <;> omega,hspan,?_⟩
  have heq : A.filter (fun x => x ∈ Z) = Z :=
    Finset.ext fun _ => mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  unfold l
  rw [sum_add_distrib,← sum_filter,heq,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm A.card]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right s hz) _

variable [Fintype V]

lemma allocate (hG : simple_graph_is_k_connected G k) (hr : Long R)
    (hk : k ≤ R.length+1) (hd : D.card+2 ≤ k)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (h : Side R T D) (hs : s+1 ≤ T.card) (hl : Linked G T s) :
    ∃ l : V → ℕ, (∀ x ∈ Ends T R, l x ≤ s+2) ∧
      (∀ x ∈ Ends T R, ∀ y ∈ Ends T R, l x ≤ span R x y) ∧
      (k-D.card)*(s+2) ≤ ∑ x ∈ Ends T R, l x := by
  classical
  let A := Ends T R
  have hA : ∀ x ∈ A, x ∈ R.support := fun _ hx => (ends_iff.mp hx).1
  have ha : k-D.card ≤ A.card := by
    by_contra! hc
    have ht := protects hG hr.1 hk h hc (fun _ hx _ _ _ => .inr hx)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by omega)
    exact h.away _ hv (hA _ (ht hv))
  have hshort : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 ≤ span R x y := by
    intro x hx y hy hn
    apply span_jump (n := 0) hr hm (hA _ hx) (hA _ hy) hn
    apply short_jump h.away hl _ _ hn
    · obtain ⟨h1,u,h2,e⟩ := ends_iff.mp hx
      refine gate_iff.mpr ⟨h1,u,e.toWalk,h2,?_⟩
      intro v hv hv'
      simp at hv
      exact hv.resolve_left (fun h' => h.away _ h2 (h' ▸ hv'))
    obtain ⟨h1,u,h2,e⟩ := ends_iff.mp hy
    refine gate_iff.mpr ⟨h1,u,e.toWalk,h2,?_⟩
    intro v hv hv'
    simp at hv
    exact hv.resolve_left (fun h' => h.away _ h2 (h' ▸ hv'))
  by_cases h0 : s = 0
  · subst s
    refine ⟨fun _ => 2,fun _ _ => le_rfl,?_,?_⟩
    · intro x hx y hy
      by_cases he : x = y
      · subst y
        simpa [span] using (show 2 ≤ R.length+1 by omega)
      exact hshort _ hx _ hy he
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right 2 ha
  obtain ⟨f,hf,hf'⟩ := select T R
  have hb : 2 ≤ (A.image f).card := by
    by_contra! h1
    have ht := card_le_card (full_cover hG hr.1 hk h hf
      (show (A.image f).card < k-D.card by omega))
    change T.card ≤ (A.image f).card at ht
    omega
  have hlong : ∀ x ∈ A, ∀ y ∈ A, f x ≠ f y → s+2 ≤ span R x y := by
    intro x hx y hy hn
    have hxy : x ≠ y := fun he => hn (congrArg f he)
    obtain ⟨u,hu,v,hv,ex,ey,hne⟩ := hf' _ hx _ hy hn
    obtain ⟨p,hp,ho,h1⟩ := hl _ hu _ hv hne
    exact span_jump hr hm (hA _ hx) (hA _ hy) hxy
      (direct_jump hp (fun _ hw => h.away _ (ho _ hw)) hxy (hA _ hx) (hA _ hy) ex ey h1)
  obtain ⟨l,hL,h1,h2⟩ := widths hA (by omega) hshort f hb hlong
  refine ⟨l,hL,h1,le_trans ?_ h2⟩
  by_cases hh : (A.image f).card < k-D.card
  · have hc : (A.image f).card+T.card*(k-D.card-(A.image f).card) ≤ A.card :=
      count_extra hG hr.1 hk h hf hh
    have ht' := Nat.mul_le_mul_right (k-D.card-(A.image f).card) hs
    have h3 := Nat.sub_add_cancel hh.le
    nlinarith only [hc,ht',ha,h3,congrArg (fun n => n*s) h3]
  nlinarith only [ha,Nat.mul_le_mul_right s (le_of_not_gt hh)]

end OP3440.Fans.Strong.Paired

namespace OP3440.Fans.Strong.Paired
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {m n k s t : ℕ} {T U A B D S : Finset V}


def slots (R : G.Walk c d) (A : Finset V) (l : V → ℕ) (b : ℕ) : Finset ℕ :=
  A.biUnion fun x => (range (l x)).image (fun i => (pos R x + (b+i))%(R.length+1))

lemma mass_eq (hA : ∀ x ∈ A, x ∈ R.support) (l : V → ℕ)
    (h : ∀ x ∈ A, ∀ y ∈ A, l x ≤ span R x y) (b : ℕ)
    (hb : ∀ x ∈ A, b+l x ≤ R.length+1) : (slots R A l b).card = ∑ x ∈ A, l x := by
  classical
  let N := R.length+1
  let g := fun x i => (pos R x + (b+i))%N
  let U := fun x => (range (l x)).image (g x)
  have hl : ∀ x ∈ A, l x ≤ N := fun x hx =>
    (h _ hx _ hx).trans (span_pos (hA _ hx) (hA _ hx)).2
  have hu : ∀ x ∈ A, (U x).card = l x := by
    intro x hx
    have hi : Set.InjOn (g x) (range (l x)) := by
      intro i hi j hj he
      have hi' : i < R.length+1 := (mem_range.mp hi).trans_le (hl _ hx)
      have hj' : j < R.length+1 := (mem_range.mp hj).trans_le (hl _ hx)
      have hbx := hb _ hx
      have hli := mem_range.mp hi
      have hlj := mem_range.mp hj
      have hp := pos_lt _ (hA _ hx)
      rcases lt_trichotomy i j with h'|h'|h'
      · exact (mod_neq hp hp (i := b+i) (j := b+j) (by omega) (by omega) (by omega) (by omega) he).elim
      · exact h'
      exact (mod_neq hp hp (i := b+j) (j := b+i) (by omega) (by omega) (by omega) (by omega) he.symm).elim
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
    have hbx := hb _ hx
    have hby := hb _ hy
    have hli := mem_range.mp hi
    have hlj := mem_range.mp hj
    exact mod_neq h1 h2 (i := b+i) (j := b+j)
      (by omega) (by omega) (by omega) (by omega) he.symm
  have hp : (A : Set V).PairwiseDisjoint U := by
    intro x hx y hy hn
    rcases lt_or_gt_of_ne (show pos R x ≠ pos R y from fun he =>
      hn (idx (hA _ hx) (hA _ hy) he)) with h1|h1
    · exact hd _ hx _ hy h1
    exact (hd _ hy _ hx h1).symm
  change (A.biUnion U).card = _
  rw [card_biUnion hp,sum_congr rfl hu]

lemma slots_in (R : G.Walk c d) (A : Finset V) (l : V → ℕ) (b : ℕ) :
    slots R A l b ⊆ range (R.length+1) := by
  intro v hv
  obtain ⟨x,_,hw⟩ := mem_biUnion.mp hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  exact mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))

lemma combined (hA : ∀ x ∈ A, x ∈ R.support) (hB : ∀ x ∈ B, x ∈ R.support)
    (hn : s+t+4 ≤ R.length+1)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, x ≠ y → s+t+4 ≤ span R x y ∧ s+t+4 ≤ span R y x)
    {l r : V → ℕ} (hl : ∀ x ∈ A, l x ≤ s+2) (hr : ∀ y ∈ B, r y ≤ t+2)
    (hl' : ∀ x ∈ A, ∀ y ∈ A, l x ≤ span R x y)
    (hr' : ∀ x ∈ B, ∀ y ∈ B, r x ≤ span R x y) :
    (∑ x ∈ A, l x) + (∑ y ∈ B, r y) ≤ R.length+1 := by
  have hd : Disjoint (slots R A l (t+2)) (slots R B r 0) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,hx,hv⟩ := mem_biUnion.mp hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,hw⟩ := mem_biUnion.mp hw
    obtain ⟨j,hj,he⟩ := mem_image.mp hw
    have hi' := (mem_range.mp hi).trans_le (hl _ hx)
    have hj' := (mem_range.mp hj).trans_le (hr _ hy)
    have hx' := pos_lt _ (hA _ hx)
    have hy' := pos_lt _ (hB _ hy)
    rw [zero_add] at he
    rcases lt_trichotomy (pos R x) (pos R y) with h|h|h
    · have h' := (hsep _ hx _ hy (fun e => h.ne (congrArg _ e))).1
      rw [span,if_pos h] at h'
      exact mod_neq hx' hy' (i := t+2+i) (j := j) (by omega) (by omega)
        (by omega) (by omega) he.symm
    · exact mod_neq hy' hx' (i := j) (j := t+2+i) (by omega) (by omega)
        (by omega) (by omega) he
    have h' := (hsep _ hx _ hy (fun e => h.ne (congrArg _ e.symm))).1
    rw [span,if_neg (not_lt_of_gt h)] at h'
    exact mod_neq hy' hx' (i := j) (j := t+2+i) (by omega) (by omega)
      (by omega) (by omega) he
  have h1 := card_le_card (union_subset (slots_in R A l (t+2)) (slots_in R B r 0))
  rw [card_union_of_disjoint hd,card_range,mass_eq hA l hl' _ (fun x hx => by have := hl _ hx; omega),
    mass_eq hB r hr' _ (fun y hy => by have := hr _ hy; omega)] at h1
  exact h1

variable [Fintype V]

lemma bound (hG : simple_graph_is_k_connected G k) (hr : Long R)
    (hk : k ≤ R.length+1) (hd : D.card+2 ≤ k)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (hT : Side R T D) (hs : s+1 ≤ T.card) (hl : Linked G T s)
    (hU : Side R U D) (ht : t+1 ≤ U.card) (hg : Linked G U t)
    (hc : ∀ x ∈ T, ∀ y ∈ U, ∃ p : G.Walk x y, p.IsPath ∧
        (∀ v ∈ p.support, v ∉ R.support) ∧ s+t+2 ≤ p.length) :
    (k-D.card)*(s+t+4) ≤ R.length+1 := by
  classical
  let A := Ends T R
  let B := Ends U R
  have hA : ∀ x ∈ A, x ∈ R.support := fun _ hx => (ends_iff.mp hx).1
  have hB : ∀ x ∈ B, x ∈ R.support := fun _ hx => (ends_iff.mp hx).1
  have ha : 2 ≤ A.card := by
    by_contra! h
    have hx := protects hG hr.1 hk hT (show A.card < k-D.card by omega)
      (fun _ hx _ _ _ => .inr hx)
    obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < T.card by omega)
    exact hT.away _ hx' (hA _ (hx hx'))
  have hb : 2 ≤ B.card := by
    by_contra! h
    have hx := protects hG hr.1 hk hU (show B.card < k-D.card by omega)
      (fun _ hx _ _ _ => .inr hx)
    obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < U.card by omega)
    exact hU.away _ hx' (hB _ (hx hx'))
  have hsep : ∀ x ∈ A, ∀ y ∈ B, x ≠ y → s+t+4 ≤ span R x y ∧ s+t+4 ≤ span R y x := by
    intro x hx y hy hn
    obtain ⟨hx',u,hu,ex⟩ := ends_iff.mp hx
    obtain ⟨hy',v,hv,ey⟩ := ends_iff.mp hy
    obtain ⟨p,hp,ho,h1⟩ := hc _ hu _ hv
    have hj := direct_jump hp ho hn hx' hy' ex ey h1
    exact ⟨span_jump hr hm hx' hy' hn hj,span_jump hr hm hy' hx' hn.symm hj.rev⟩
  have hn : s+t+4 ≤ R.length+1 := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B.erase x).card by rw [card_erase_eq_ite]; split <;> omega)
    obtain ⟨h1,h2⟩ := mem_erase.mp hy
    exact (hsep _ hx _ h2 h1.symm).1.trans (span_pos (hA _ hx) (hB _ h2)).2
  obtain ⟨l,h1,h2,h3⟩ := allocate hG hr hk hd hm hT hs hl
  obtain ⟨r,h4,h5,h6⟩ := allocate hG hr hk hd hm hU ht hg
  have h7 := combined hA hB hn hsep h1 h4 h2 h5
  rw [show s+t+4 = (s+2)+(t+2) by omega, Nat.mul_add]
  exact (Nat.add_le_add h3 h6).trans h7

end OP3440.Fans.Strong.Paired

theorem op3440_two_exterior_sets_circumference {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {c : V} (C : G.Walk c c) (hC : C.IsCycle)
    (hmax : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ C.length)
    (D T U : Finset V) (hd : D.card+2 ≤ k)
    (hT : ∀ x ∈ T, x ∉ C.support ∧ x ∉ D ∧
      ∀ y, G.Adj x y → y ∈ T ∨ y ∈ C.support ∨ y ∈ D)
    (hU : ∀ x ∈ U, x ∉ C.support ∧ x ∉ D ∧
      ∀ y, G.Adj x y → y ∈ U ∨ y ∈ C.support ∨ y ∈ D)
    (s t : ℕ) (hs : s+1 ≤ T.card) (ht : t+1 ≤ U.card)
    (hl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ T) ∧ s ≤ p.length)
    (hg : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ U) ∧ t ≤ p.length)
    (hc : ∀ x ∈ T, ∀ y ∈ U,
      ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∉ C.support) ∧ s+t+2 ≤ p.length) :
    (k-D.card)*(s+t+4) ≤ C.length := by
  classical
  have h1 := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hmax
  have he := SimpleGraph.Walk.length_dropLast_add_one hC.not_nil
  have hm := OP3440.edge_max (SimpleGraph.Walk.adj_penultimate hC.not_nil) he (by omega) hmax
  have hT' : OP3440.Fans.Strong.Paired.Side C.dropLast T D := by
    refine ⟨?_,fun v hv => (hT _ hv).2.1,?_⟩
    · simpa only [OP3440.mem_dl hC] using (show ∀ v ∈ T, v ∉ C.support from fun v hv => (hT _ hv).1)
    intro v hv w e
    simpa only [OP3440.mem_dl hC] using (hT _ hv).2.2 _ e
  have hU' : OP3440.Fans.Strong.Paired.Side C.dropLast U D := by
    refine ⟨?_,fun v hv => (hU _ hv).2.1,?_⟩
    · simpa only [OP3440.mem_dl hC] using (show ∀ v ∈ U, v ∉ C.support from fun v hv => (hU _ hv).1)
    intro v hv w e
    simpa only [OP3440.mem_dl hC] using (hU _ hv).2.2 _ e
  rw [← he]
  refine OP3440.Fans.Strong.Paired.bound (R := C.dropLast) hG ⟨hC.isPath_dropLast,hm⟩
    (by omega) hd (fun x Q h => (hmax x Q h).trans_eq he.symm) hT' hs hl hU' ht hg ?_
  simpa only [OP3440.mem_dl hC] using hc
