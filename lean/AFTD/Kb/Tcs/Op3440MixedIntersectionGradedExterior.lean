import AFTD.Prelude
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
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Rate

/-!
# op3440_mixed_intersection_graded_exterior

Topic: graphs   Node: 5af6e3d9f5f7

Provenance: original. Related work: Original conditional result for OP-3440, arXiv:2612.14683, Conjecture 1. Refines the component attachment method of arXiv:2606.03696 and uses op3440_two_exterior_sets_circumference for the direct contact counting lemmas.

In a finite simple k-connected graph with k ≥ 2, let P be a longest simple path and C a longest simple cycle. Let T be outside C, with all edges leaving T going to C. Let A ⊆ T have at least two vertices. Suppose 2 ≤ s ≤ |T| and 2|T ∖ A| ≤ s. Any two distinct vertices of T are joined inside T by a simple path of at least s−2 edges plus one edge for each endpoint in A. If every s+2 consecutive vertices of P include a vertex of C, then P and C share at least k vertices.
-/

namespace OP3440.Fans.Strong.Paired
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {s k n : ℕ} {T A B D X Y : Finset V}

noncomputable def switches (_X Y : Finset V) (g j : V → V) :=
  Y.filter fun x => j x ∉ Y ∨ g x ≠ g (j x)

lemma switch_count (hX : ∀ x ∈ X, x ∈ R.support) (g j : V → V)
    (hY : Y ⊆ X)
    (hj : ∀ x ∈ X, j x ∈ X ∧ ∀ y ∈ X, span R x (j x) ≤ span R x y)
    (h : ∀ x ∈ Y, ∃ z ∈ X, z ∉ Y ∨ g x ≠ g z) :
    (Y.image g).card ≤ (switches X Y g j).card := by
  classical
  have hsub : Y.image g ⊆ (switches X Y g j).image g := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨z,hz,hz'⟩ := h u hu
    let F := Y.filter fun x => g x = g u
    obtain ⟨x,hx,hmin⟩ := exists_min_image F (fun x => span R x z)
      ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have h1 := hj _ (hY hx)
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,he⟩
    by_contra! hn
    have h2 : j x ∈ F := mem_filter.mpr ⟨hn.1,hn.2.symm.trans he⟩
    have h3 : span R x (j x) < span R x z := by
      apply lt_of_le_of_ne (h1.2 _ hz)
      intro heq
      have hjx := pos_lt R (hX _ h1.1)
      have hz1 := pos_lt R (hX _ hz)
      have hx1 := pos_lt R (hX _ (hY hx))
      have h4 : j x = z := by
        apply idx (hX _ h1.1) (hX _ hz)
        unfold span at heq
        split_ifs at heq <;> omega
      rw [h4] at h2
      exact hz'.elim (fun h => h (mem_filter.mp h2).1) (fun h => h (mem_filter.mp h2).2.symm)
    exact (span_down (hX _ (hY hx)) (hX _ h1.1) (hX _ hz) h3).not_ge (hmin _ h2)
  exact (card_le_card hsub).trans card_image_le

lemma next_map (hX : ∀ x ∈ X, x ∈ R.support) (hn : 2 ≤ X.card) :
    ∃ j : V → V, (∀ x ∈ X, j x ∈ X ∧ ∀ y ∈ X, span R x (j x) ≤ span R x y) ∧
      (∀ x ∈ X, x ≠ j x) ∧ Set.InjOn j ↑X := by
  classical
  have hex : ∀ x, ∃ y ∈ X, ∀ z ∈ X, span R x y ≤ span R x z :=
    fun x => exists_min_image X (span R x) (card_pos.mp (by omega))
  choose j hj hmin using hex
  have hne (x) (hx : x ∈ X) : x ≠ j x := by
    intro he
    have hall : X ⊆ {x} := by
      intro y hy
      apply mem_singleton.mpr
      have h1 := hmin x y hy
      rw [← he] at h1
      have := pos_lt _ (hX _ hx)
      have := pos_lt _ (hX _ hy)
      apply idx (hX _ hy) (hX _ hx)
      unfold span at h1
      split_ifs at h1 <;> omega
    have := card_le_card hall
    simp only [card_singleton] at this
    omega
  refine ⟨j,fun x _ => ⟨hj x,hmin x⟩,hne,?_⟩
  intro x hx y hy he
  have ha := hmin x y hy
  have hb := hmin y x hx
  rw [← he] at hb
  have hx' := hX _ hx
  have hy' := hX _ hy
  have hj' := hX _ (hj x)
  have hxj : pos R x ≠ pos R (j x) := fun e => hne _ hx (idx hx' hj' e)
  have hyj : pos R y ≠ pos R (j x) := fun e => hne _ hy ((idx hy' hj' e).trans he)
  have := pos_lt R hx'
  have := pos_lt R hy'
  have := pos_lt R hj'
  apply idx hx' hy'
  unfold span at ha hb
  split_ifs at ha hb <;> omega


variable [Fintype V]

lemma price (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (h : Side R T D) (hs : 2 ≤ s) (ht : s ≤ T.card)
    (hX : ∀ x ∈ X, x ∈ R.support) (hTX : Ends T R ⊆ X) (hn : 2 ≤ X.card)
    (hsx : s = 2 ∨ 2 ≤ k-D.card)
    {f j : V → V} (hf : ∀ x ∈ Ends T R, ∀ v ∈ T, G.Adj v x → f x = v ∨ f x = x)
    (hj : ∀ x ∈ X, j x ∈ X ∧ ∀ y ∈ X, span R x (j x) ≤ span R x y) :
    s*(k-D.card) ≤ (Ends T R).card + (switches X (Ends T R) f j).card*(s-1) := by
  let Y := Ends T R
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
    have h1 := count_extra hG hr hk h hf (lt_of_not_ge hb)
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
    have h2 := card_le_card (full_cover hG hr hk h hf hn')
    exact (show ¬ T.card ≤ b by omega) h2
  have hs' : s = 2 := hsx.resolve_right (by omega)
  have h3 : 2 ≤ Y.card := by rw [heq]; exact hn
  change s*(k-D.card) ≤ Y.card + _
  rw [hs']
  omega

lemma price_card (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (h : Side R T ∅) (hs : 2 ≤ s) (ht : s ≤ T.card) (hk' : 2 ≤ k)
    {f : V → V} (hf : ∀ x ∈ Ends T R, ∀ v ∈ T, G.Adj v x → f x = v ∨ f x = x) :
    2 ≤ (Ends T R).card := by
  by_contra! hn
  have h1 : ((Ends T R).image f).card < k-(∅ : Finset V).card := by
    rw [card_empty,Nat.sub_zero]
    exact card_image_le.trans_lt (by omega)
  have h2 := (card_le_card (full_cover hG hr hk h hf h1)).trans card_image_le
  omega


end OP3440.Fans.Strong.Paired

namespace OP3440.Fans.Strong.Paired
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {s k n : ℕ} {T A B D X Y : Finset V}

def gain (A : Finset V) (u : V) : ℕ := if u ∈ A then 1 else 0

def Graded (G : SimpleGraph V) (T A : Finset V) (s : ℕ) :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ q : G.Walk x y,
    q.IsPath ∧ (∀ v ∈ q.support, v ∈ T) ∧ s-2 + gain A x + gain A y ≤ q.length

noncomputable def rate (X Y : Finset V) (s : ℕ) (f g j : V → V) (x : V) :=
  1 + (if x ∈ switches X X f j then s-1 else 0) +
    gain Y (j x) + gain (switches X Y g j) x

lemma high_span (hr : Long R)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (hn : x ≠ y) (hx : x ∈ R.support) (hy : y ∈ R.support)
    (ht : ∀ v ∈ T, v ∉ R.support) (hl : Graded G T A s) (hs : 2 ≤ s)
    (hu : u ∈ T) (hv : v ∈ T) (he : u ≠ v) (ex : G.Adj u x) (ey : G.Adj v y) :
    s + gain A u + gain A v ≤ span R x y := by
  obtain ⟨p,hp,hq,h⟩ := hl u hu v hv he
  have h1 := direct_jump hp (fun _ hw => ht _ (hq _ hw)) hn hx hy ex ey h
  have h2 := span_jump hr hm hx hy hn h1
  omega

lemma one_high (hr : Long R)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (hn : x ≠ y) (hx : x ∈ Ends T R) (hy : y ∈ Ends T R)
    (ht : ∀ v ∈ T, v ∉ R.support) (hl : Graded G T A s) (hs : 2 ≤ s)
    (ha : A ⊆ T) (hx' : x ∈ Ends A R ∨ y ∈ Ends A R)
    (h : ∃ u ∈ T, ∃ v ∈ T, G.Adj u x ∧ G.Adj v y ∧ u ≠ v) :
    s+1 ≤ span R x y := by
  obtain ⟨u,hu,v,hv,ex,ey,he⟩ := h
  have hh {u v : V} := high_span (u := u) (v := v) hr hm hn (ends_iff.mp hx).1 (ends_iff.mp hy).1 ht hl hs
  have h1 := hh hu hv he ex ey
  rcases hx' with hx'|hy'
  · obtain ⟨_,a,ha',e⟩ := ends_iff.mp hx'
    by_cases he' : a = v
    · subst v; rw [show gain A a = 1 by simp [gain,ha']] at h1; omega
    have h2 := hh (ha ha') hv he' e ey
    rw [show gain A a = 1 by simp [gain,ha']] at h2
    omega
  obtain ⟨_,a,ha',e⟩ := ends_iff.mp hy'
  by_cases he' : u = a
  · subst u; rw [show gain A a = 1 by simp [gain,ha']] at h1; omega
  have h2 := hh hu (ha ha') he' ex e
  rw [show gain A a = 1 by simp [gain,ha']] at h2
  omega

lemma effort_le {F X Y H : Prop} [Decidable F] [Decidable Y] [Decidable (X ∧ (¬Y ∨ H))]
    (hs : 2 ≤ s) (hn : 2 ≤ n) (h0 : F → s ≤ n)
    (h1 : F → X ∨ Y → s+1 ≤ n) (h2 : X → Y → H → s+2 ≤ n) :
    1 + (if F then s-1 else 0) + (if Y then 1 else 0) +
      (if X ∧ (¬Y ∨ H) then 1 else 0) ≤ n := by
  by_cases hb : X ∧ (¬Y ∨ H)
  · rw [if_pos hb]
    by_cases hy : Y
    · have := h2 hb.1 hy (hb.2.resolve_left (not_not.mpr hy))
      rw [if_pos hy]
      split <;> omega
    rw [if_neg hy]
    split
    next hf => have := h1 hf (.inl hb.1); omega
    next => omega
  rw [if_neg hb]
  by_cases hf : F
  · rw [if_pos hf]
    by_cases hy : Y
    · rw [if_pos hy]; have := h1 hf (.inr hy); omega
    rw [if_neg hy]; have := h0 hf; omega
  rw [if_neg hf]
  split <;> omega

lemma pay_rate (hr : Long R)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (ht : ∀ v ∈ T, v ∉ R.support) (hl : Graded G T A s) (hs : 2 ≤ s)
    (ha : A ⊆ T) {f g j : V → V}
    (hf : ∀ x ∈ Ends T R, ∀ y ∈ Ends T R, f x ≠ f y →
      ∃ u ∈ T, ∃ v ∈ T, G.Adj u x ∧ G.Adj v y ∧ u ≠ v)
    (hg : ∀ x ∈ Ends A R, ∀ y ∈ Ends A R, g x ≠ g y →
      ∃ u ∈ A, ∃ v ∈ A, G.Adj u x ∧ G.Adj v y ∧ u ≠ v)
    (hx : x ∈ Ends T R) (hy : j x ∈ Ends T R) (hn : x ≠ j x) :
    rate (Ends T R) (Ends A R) s f g j x ≤ span R x (j x) := by
  have hh {u v : V} := high_span (u := u) (v := v) hr hm hn (ends_iff.mp hx).1 (ends_iff.mp hy).1 ht hl hs
  have h2 : 2 ≤ span R x (j x) := by
    have hL : Linked G T 0 := by
      intro u hu v hv he
      obtain ⟨p,hp,hw,-⟩ := hl _ hu _ hv he
      exact ⟨p,hp,hw,Nat.zero_le _⟩
    have he : Ends T R ⊆ Gates T R := by
      intro x hx
      obtain ⟨hm,u,hu,e⟩ := ends_iff.mp hx
      refine gate_iff.mpr ⟨hm,u,.cons e .nil,hu,?_⟩
      intro v hv hv'
      simp at hv
      exact hv.resolve_left (fun h => ht _ hu (h ▸ hv'))
    exact span_jump hr hm (ends_iff.mp hx).1 (ends_iff.mp hy).1 hn
      (short_jump ht hL (he hx) (he hy) hn)
  have hb : x ∈ switches (Ends T R) (Ends T R) f j ↔ f x ≠ f (j x) := by
    simp [switches,hx,hy]
  have hc : x ∈ switches (Ends T R) (Ends A R) g j ↔
      x ∈ Ends A R ∧ (j x ∉ Ends A R ∨ g x ≠ g (j x)) := mem_filter
  unfold rate gain
  simp only [hb,hc]
  apply effort_le hs h2
  · intro h4
    obtain ⟨u,hu,v,hv,e,e',he⟩ := hf _ hx _ hy h4
    have := hh hu hv he e e'
    omega
  · exact fun h4 h6 => one_high hr hm hn hx hy ht hl hs ha h6 (hf _ hx _ hy h4)
  intro h1 h2 h3
  obtain ⟨u,hu,v,hv,e,e',he⟩ := hg _ h1 _ h2 h3
  have h4 := hh (ha hu) (ha hv) he e e'
  simp only [gain,if_pos hu,if_pos hv] at h4
  omega


lemma rate_sum (X Y : Finset V) (s : ℕ) (f g j : V → V)
    (hj : ∀ x ∈ X, j x ∈ X) (hi : Set.InjOn j ↑X) (hY : Y ⊆ X) :
    ∑ x ∈ X, rate X Y s f g j x =
      X.card + (switches X X f j).card*(s-1) +
      Y.card + (switches X Y g j).card := by
  have h1 : X.image j = X := eq_of_subset_of_card_le (image_subset_iff.mpr hj)
    (card_image_of_injOn hi).ge
  have h2 : ∑ x ∈ X, gain Y (j x) = Y.card := by
    rw [← sum_image hi,h1]
    unfold gain
    have he : X.filter (fun x => x ∈ Y) = Y := by
      ext x; exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hY h,h⟩⟩
    rw [← sum_filter,he,sum_const,smul_eq_mul,mul_one]
  have he (Z : Finset V) (h : Z ⊆ X) : X.filter (fun x => x ∈ Z) = Z := by
    ext x; exact mem_filter.trans ⟨fun h => h.2,fun h' => ⟨h h',h'⟩⟩
  unfold rate
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,h2]
  unfold gain
  rw [← sum_filter,← sum_filter,he (switches X X f j) (filter_subset _ _),
    he (switches X Y g j) ((filter_subset _ _).trans hY)]
  simp [sum_const,smul_eq_mul]

variable [Fintype V]

lemma variable_size (hG : simple_graph_is_k_connected G k) (hr : Long R) (hk : k ≤ R.length+1)
    (hk' : 2 ≤ k)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (ht : Side R T ∅) (hl : Graded G T A s) (hs : 2 ≤ s) (hs' : s ≤ T.card)
    (ha : A ⊆ T) (ha' : 2 ≤ A.card) :
    s*k + 2*(k-(T \ A).card) ≤ R.length+1 := by
  let X := Ends T R
  let Y := Ends A R
  have hX : ∀ x ∈ X, x ∈ R.support := fun _ hx => (ends_iff.mp hx).1
  have hY : Y ⊆ X := by
    intro x hx
    obtain ⟨hx,v,hv,e⟩ := ends_iff.mp hx
    exact ends_iff.mpr ⟨hx,v,ha hv,e⟩
  have hA : Side R A (T \ A) := by
    refine ⟨fun _ hv => ht.away _ (ha hv),fun _ hv h => (mem_sdiff.mp h).2 hv,?_⟩
    intro v hv w e
    rcases ht.exits _ (ha hv) w e with h|h|h
    · by_cases hw : w ∈ A
      · exact .inl hw
      exact .inr (.inr (mem_sdiff.mpr ⟨h,hw⟩))
    · exact .inr (.inl h)
    exact (notMem_empty _ h).elim
  obtain ⟨f,hf,hf'⟩ := select T R
  obtain ⟨g,hg,hg'⟩ := select A R
  have hn := price_card hG hr.1 hk ht hs hs' hk' hf
  obtain ⟨j,hj,he,hi⟩ := next_map hX hn
  have h1 := price hG hr.1 hk ht hs hs' hX (Subset.refl _) hn
    (.inr (by simpa using hk')) hf hj
  have h2 := price hG hr.1 hk hA (s := 2) le_rfl ha' hX hY hn (.inl rfl) hg hj
  simp only [card_empty,Nat.sub_zero] at h1
  simp only [Nat.reduceSub,mul_one] at h2
  have h3 := span_count hX (rate X Y s f g j) (fun x hx y hy =>
    (pay_rate (j := j) hr hm ht.away hl hs ha hf' hg' hx (hj x hx).1 (he x hx)).trans
      ((hj x hx).2 y hy))
  rw [rate_sum X Y s f g j (fun _ hx => (hj _ hx).1) hi hY] at h3
  exact (Nat.add_le_add h1 h2).trans ((Nat.add_assoc _ _ _).ge.trans h3)
end OP3440.Fans.Strong.Paired

namespace OP3440.Fans.Strong.Paired
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {s k n : ℕ} {T A B D X Y : Finset V}

variable [Fintype V]

lemma rise (hG : simple_graph_is_k_connected G k) (hc : C.IsCycle) (hs : 2 ≤ s)
    (hk : 2 ≤ k) (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ C.length)
    (ht : Side C T ∅) (ha : A ⊆ T) (ha' : 2 ≤ A.card) (hs' : s ≤ T.card)
    (hl : Graded G T A s) (h : Detour P) :
    s*k + 2*(k-(T \ A).card) + s ≤ P.length+1 := by
  have h1 := op3440_k_connected_longest_cycle_length_gt G k hk hG C hc hm
  have he := length_dropLast_add_one hc.not_nil
  have hr := edge_max (adj_penultimate hc.not_nil) he (by omega) hm
  have ht' : Side C.dropLast T ∅ := by
    refine ⟨?_,ht.outside,?_⟩
    · simpa only [mem_dl hc] using ht.away
    intro v hv w e
    simpa only [mem_dl hc] using ht.exits _ hv w e
  have hsize := variable_size (R := C.dropLast) hG ⟨hc.isPath_dropLast,hr⟩ (by omega) hk
    (fun x Q h => (hm x Q h).trans_eq he.symm) ht' hl hs hs' ha ha'
  obtain ⟨f,hf,-⟩ := select T C.dropLast
  have hh := price_card hG hc.isPath_dropLast (by omega) ht' hs hs' hk hf
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Ends T C.dropLast).card by omega)
  obtain ⟨hx,v,hv,e⟩ := ends_iff.mp hx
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
  have hd := (cons_isPath_iff e Q.dropLast).mpr
    ⟨hq.isPath_dropLast,fun h => ht.away _ hv (hQ _ h)⟩
  have hpq := join hp hd (by
    intro w hw hw'
    exact (List.mem_cons.mp hw').resolve_right (fun h => ht.away _ (hp' _ hw) (hQ _ h)))
  have hle := h.2 _ _ _ hpq
  rw [length_append,length_cons,length_dropLast_add_one hq.not_nil] at hle
  have hlen : Q.length = C.length := length_rotate C x hx'
  omega
end OP3440.Fans.Strong.Paired

theorem op3440_mixed_intersection_graded_exterior {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (T A : Finset V) (ht : ∀ v ∈ T, v ∉ C.support)
    (hex : ∀ v ∈ T, ∀ x, G.Adj v x → x ∈ T ∨ x ∈ C.support)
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
  have hT : OP3440.Fans.Strong.Paired.Side C T ∅ :=
    ⟨ht,fun _ _ => Finset.notMem_empty _,fun v hv x e => (hex v hv x e).imp_right Or.inl⟩
  have h1 := OP3440.Fans.Strong.Paired.rise (P := P) hG hC hs hk hCmax hT ha ha' hs' hl ⟨hP,hPmax⟩
  have h2 : k*(s+2) ≤ P.length+1 := by rw [Nat.mul_add,Nat.mul_comm k s]; omega
  have h3 : (S.card+1)*(s+1+1) ≤ P.length+1 := (Nat.mul_le_mul_right (s+2) hn).trans h2
  obtain ⟨i,hi,h⟩ := OP3440.Fans.Strong.blank_indices hP h3
  obtain ⟨j,hj,hj',hjc⟩ := hgap i hi
  exact h j hj hj' ((hS _).mpr ⟨P.getVert_mem_support j,hjc⟩)
