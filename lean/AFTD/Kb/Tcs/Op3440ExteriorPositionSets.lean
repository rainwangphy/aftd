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
import AFTD.Kb.Tcs.Op3440VariableFanCircumference
import AFTD.Kb.Tcs.Op3440WeightedTwoLegs
import AFTD.Kb.Tcs.Op3440IntervalCircumference
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Support

/-!
# op3440_exterior_position_sets

Topic: graphs   Node: c0aea51804c3

Provenance: original. Related work: For OP-3440, arXiv:2612.14683, Conjecture 1. Extend the exterior fan argument of op3440_external_path_circumference by charging both ends of a position interval. Compare arXiv:2611.07145, Lemma 7. Compare arXiv:2606.03696 on component attachments and arXiv:0905.1394 on paths outside longest cycles. Experiment 61244 checks chains with cut vertices.

In a finite k-connected simple graph with k≥3 let C be a longest cycle and T a nonempty connected vertex set outside C. Let n be a nonnegative integer. Give each integer i from 0 to n a subset A(i) of T of size at least k−3, and at least k−1 at 0 and n. There is a set D disjoint from A(i) of size at most three, at most one for i equal to 0 or n, meeting every simple path outside C from A(i) to T minus A(i). The set D can depend on i. For every ordered pair i,j and distinct a in A(i) and b in A(j) there is a simple path inside T from a to b of length at least i−j. Then the length of C strictly exceeds (k−1)(n+2).
-/

namespace OP3440.Fans.Strong.Paired.Layer.Tower
open SimpleGraph SimpleGraph.Walk Finset Rect Sweep
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V]
  {a b c d u v w x y z : V} {R : G.Walk c d} {C : G.Walk c c} {P : G.Walk a b}
  {s k n m h t l : ℕ} {T A B D X Y : Finset V} {f g j : V → V}

def Section (T : Finset V) (R : G.Walk c d) (A X : Finset V) : Prop :=
  X ⊆ Gates A (T \ A) R ∧
    ∀ y ∈ X, ∀ x ∈ Gates A (T \ A) R, pos R x < pos R y →
      ∀ z, Stops A (T \ A) R z x → Stops A (T \ A) R z y → False

lemma choose_section (hG : simple_graph_is_k_connected G k) (hr : R.IsPath)
    (hk : k ≤ R.length+1) (ht : ∀ v ∈ T, v ∉ R.support) (hm : m ≤ A.card) (hc : m+D.card ≤ k)
    (hd : ∀ x ∈ A, x ∉ D)
    (hsep : ∀ a ∈ A, ∀ b ∈ T, b ∉ A → ∀ p : G.Walk a b, p.IsPath →
      (∀ v ∈ p.support, v ∉ R.support) → ∃ v ∈ p.support, v ∈ D) :
    ∃ X, Section T R A X ∧ m ≤ X.card := by
  classical
  let E := Gates A (T \ A) R
  obtain ⟨f,hf,hf'⟩ := labels A (T \ A) R
  let X := E.filter fun y => ∀ x ∈ E, f x = f y → pos R y ≤ pos R x
  have hX : X ⊆ E := filter_subset _ _
  refine ⟨X,⟨hX,fun y hy x hx hlt z h1 h2 =>
    hlt.not_ge ((mem_filter.mp hy).2 x hx (hf' _ hx _ (hX hy) z h1 h2))⟩,?_⟩
  have he : E.image f ⊆ X.image f := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨y,hy,hmin⟩ := exists_min_image (E.filter fun v => f v = f x) (pos R)
      ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,fun z hz h => hmin z (mem_filter.mpr
      ⟨hz,h.trans he⟩)⟩,he⟩
  apply le_trans _ ((card_le_card he).trans card_image_le)
  by_contra! hlt
  have hsize : (E.image f ∪ D).card < k := lt_of_le_of_lt (card_union_le ..) (by omega)
  have hsub : A ⊆ E.image f ∪ D := by
    apply Strong.covers hG hr hk hsize
    intro x hx a p hp
    have hh' := p.bypass_isPath
    have hr' := hp.simplify
    suffices ∃ w ∈ p.bypass.support, w ∈ E.image f ∪ D by
      obtain ⟨w,hw,hm⟩ := this
      exact ⟨w,p.support_bypass_subset_support hw,hm⟩
    generalize p.bypass = q at hh' hr' ⊢
    by_cases hh : ∀ v ∈ q.support, v ∉ T \ A
    · have hl : Lands A (T \ A) R q := ⟨hr'.1,hr'.2,hh⟩
      have hx' : x ∈ E := gate_iff.mpr ⟨(Strong.gate_iff.mp hx).1,a,q,hl⟩
      exact ⟨f x,hf _ hx' q hl,mem_union_left _ (mem_image_of_mem _ hx')⟩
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
  have hh : A ⊆ E.image f := fun v hv => (mem_union.mp (hsub hv)).resolve_right (hd v hv)
  exact hlt.not_ge (hm.trans (card_le_card hh))

lemma common (ha : a ∈ A) {p : G.Walk a x} {q : G.Walk b y}
    (hp : Leg T R p) (hq : Leg T R q) (hp' : z ∈ p.support) (hq' : z ∈ q.support) :
    y ∈ Gates A (T \ A) R := by
  obtain ⟨r,t,rfl⟩ := mem_support_iff_exists_append.mp hp'
  have hi (w) (hw : w ∈ r.support) := hp.left w (support_subset_support_append_left _ _ hw)
  have hj (w) (hw : w ∈ r.support) (hw' : w ∈ R.support) : w = z := by
    have he := hp.right w (support_subset_support_append_left _ _ hw) hw'
    by_contra h
    exact hp.path.ne_of_mem_support_of_append h hw (he.symm ▸ t.end_mem_support) rfl
  obtain ⟨l,hl,-⟩ := graft hq hq' hp.start hi hj
  exact gate_iff.mpr ⟨hq.stop,a,l,hl.lands ha⟩

lemma section_pair (ht : ∀ v ∈ T, v ∉ R.support) (ha : A ⊆ T) (hb : B ⊆ T)
    (hX : Section T R A X) (hY : Section T R B Y)
    (hx : x ∈ X) (hy : y ∈ Y) (hlt : pos R x < pos R y) :
    ∃ a ∈ A, ∃ b ∈ B, Duo T R x y a b ∨ Duo T R y x a b := by
  obtain ⟨u,hu,r,hr⟩ := reach ht ha (hX.1 hx)
  obtain ⟨v,hv,s,hs⟩ := reach ht hb (hY.1 hy)
  by_cases h : x ∈ Gates B (T \ B) R
  · obtain ⟨a,ha',b,hb',p,q,hp,hq,hd⟩ := duo_of_switch ht hb hr.stop hs.stop (hY.2 _ hy _ h hlt)
    rcases augment hp hq hr hd (.inl rfl) with ⟨l,hl,hl'⟩|⟨l,hl,hl'⟩
    · exact ⟨u,hu,b,hb',.inl ⟨l,q,hl,hq,hl'⟩⟩
    exact ⟨u,hu,a,ha',.inr ⟨l,p,hl,hp,hl'⟩⟩
  exact ⟨u,hu,v,hv,.inl ⟨r,s,hr,hs,fun _ h1 h2 => h (common hv hs hr h2 h1)⟩⟩

lemma duo_via (ht : ∀ v ∈ T, v ∉ R.support) (hd : Duo T R x y a b)
    (hl : a ≠ b → ∃ r : G.Walk a b, r.IsPath ∧ (∀ v ∈ r.support, v ∈ T) ∧ s ≤ r.length) :
    Via T R x y s := by
  obtain ⟨p,q,hp,hq,hd⟩ := hd
  have hn : a ≠ b := fun e => hd p.start_mem_support (e.symm ▸ q.start_mem_support)
  obtain ⟨r,hr,hw,hL⟩ := hl hn
  have h1 := join hp.path.reverse hr (fun v hv h => hp.left _ (by simpa using hv) (hw _ h))
  refine ⟨(p.reverse.append r).append q,?_,?_,?_,b,support_subset_support_append_right _ _
    q.start_mem_support,hq.start⟩
  · apply join h1 hq.path
    intro v hv h
    rw [mem_support_append_iff,support_reverse,List.mem_reverse] at hv
    exact hq.left _ h (hw _ (hv.resolve_left (fun h' => hd h' h)))
  · have h2 : p.length ≠ 0 := fun he => ht a hp.start
      ((eq_of_length_eq_zero (p := p) he).symm ▸ hp.stop)
    have h3 : q.length ≠ 0 := fun he => ht b hq.start
      ((eq_of_length_eq_zero (p := q) he).symm ▸ hq.stop)
    rw [length_append,length_append,length_reverse]
    omega
  intro v hv h
  rw [mem_support_append_iff,mem_support_append_iff,support_reverse,List.mem_reverse] at hv
  rcases hv with (hv|hv)|hv
  · exact .inl (hp.right _ hv h)
  · exact (ht _ (hw _ hv) h).elim
  exact .inr (hq.right _ hv h)

lemma two_sections (ht : ∀ v ∈ T, v ∉ R.support) (ha : A ⊆ T) (hb : B ⊆ T)
    (hX : Section T R A X) (hY : Section T R B Y)
    (hx : x ∈ X) (hy : y ∈ Y) (hne : x ≠ y)
    (hl : ∀ a ∈ A, ∀ b ∈ B, a ≠ b →
      ∃ r : G.Walk a b, r.IsPath ∧ (∀ v ∈ r.support, v ∈ T) ∧ s ≤ r.length) :
    Via T R x y s := by
  have hh : pos R x ≠ pos R y := fun h => hne (idx (gate_iff.mp (hX.1 hx)).1 (gate_iff.mp (hY.1 hy)).1 h)
  rcases lt_or_gt_of_ne hh with h|h
  · obtain ⟨a,hu,b,hv,he⟩ := section_pair ht ha hb hX hY hx hy h
    rcases he with he|he
    · exact duo_via ht he (hl _ hu _ hv)
    exact (duo_via ht he (hl _ hu _ hv)).rev
  obtain ⟨a,hu,b,hv,he⟩ := section_pair ht hb ha hY hX hy hx h
  have hrev : a ≠ b → ∃ r : G.Walk a b, r.IsPath ∧ (∀ v ∈ r.support, v ∈ T) ∧ s ≤ r.length := by
    intro hn
    obtain ⟨q,hq,hw,hq'⟩ := hl _ hv _ hu hn.symm
    exact ⟨q.reverse,hq.reverse,fun _ h => hw _ (by simpa using h),by simpa using hq'⟩
  rcases he with he|he
  · exact (duo_via ht he hrev).rev
  exact duo_via ht he hrev

lemma spread (hG : simple_graph_is_k_connected G k) (hk : 3 ≤ k)
    (hr : Long R) (hb : k ≤ R.length+1)
    (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (ht : ∀ v ∈ T, v ∉ R.support) (hT : T.Nonempty) (hL : Linked G T 0)
    (A Z : ℕ → Finset V) (ha : ∀ i ≤ n, A i ⊆ T)
    (hz : ∀ i ≤ n, Section T R (A i) (Z i))
    (hc : ∀ i ≤ n, (if i = 0 ∨ i = n then k-1 else k-3) ≤ (Z i).card)
    (hl : ∀ i ≤ n, ∀ j ≤ n, ∀ a ∈ A i, ∀ b ∈ A j, a ≠ b →
      ∃ r : G.Walk a b, r.IsPath ∧ (∀ v ∈ r.support, v ∈ T) ∧ i ≤ r.length+j) :
    (k-1)*(n+2) < R.length+1 := by
  classical
  let I := fun x => (range (n+1)).filter fun i => x ∈ Z i
  let X := univ.filter fun x => (I x).Nonempty
  have hx (x) (h : x ∈ X) : (I x).Nonempty := (mem_filter.mp h).2
  have hI (i) (x) : i ∈ I x ↔ i ≤ n ∧ x ∈ Z i := by simp [I,Nat.lt_succ_iff]
  have hX : ∀ x ∈ X, x ∈ R.support := by
    intro x h
    obtain ⟨i,hi⟩ := hx x h
    obtain ⟨hi,hi'⟩ := (hI _ _).mp hi
    exact (gate_iff.mp ((hz _ hi).1 hi')).1
  have hex : ∀ x, ∃ f g, x ∈ X → f ∈ I x ∧ g ∈ I x ∧ ∀ i ∈ I x, f ≤ i ∧ i ≤ g := by
    intro x
    by_cases h : x ∈ X
    · exact ⟨_,_,fun _ => ⟨min'_mem _ (hx x h),max'_mem _ (hx x h),
        fun _ hi => ⟨min'_le _ _ hi,le_max' _ _ hi⟩⟩⟩
    exact ⟨0,0,fun he => (h he).elim⟩
  choose f g hf using hex
  have hit (i) (hi : i ≤ n) (x) (h : x ∈ Z i) : x ∈ X ∧ f x ≤ i ∧ i ≤ g x := by
    have hh := (hI i x).mpr ⟨hi,h⟩
    have h1 : x ∈ X := mem_filter.mpr ⟨mem_univ _,i,hh⟩
    exact ⟨h1,(hf _ h1).2.2 i hh⟩
  have h0 : k-1 ≤ (X.filter (fun x => f x = 0)).card := by
    apply le_trans (show k-1 ≤ (Z 0).card by simpa using hc 0 (Nat.zero_le _))
    apply card_le_card
    intro x h
    obtain ⟨hx,h1,_⟩ := hit 0 (Nat.zero_le _) x h
    exact mem_filter.mpr ⟨hx,by omega⟩
  have hn : k-1 ≤ (X.filter (fun x => g x = n)).card := by
    apply le_trans (show k-1 ≤ (Z n).card by simpa using hc n le_rfl)
    apply card_le_card
    intro x h
    obtain ⟨hx,_,h2⟩ := hit n le_rfl x h
    exact mem_filter.mpr ⟨hx,le_antisymm ((hI _ _).mp (hf x hx).2.1).1 h2⟩
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (show 0 < k-1 by omega) hn)
  apply via_measure hG hk hr hb hm hL hT ht hX
    (fun x h => ((hf _ h).2.2 _ (hf _ h).1).2) h0 ⟨y,mem_filter.mp hy⟩ _ (.inr hn)
  · intro x hx y hy hne
    obtain ⟨hi,h1⟩ := (hI _ _).mp (hf x hx).2.1
    obtain ⟨hj,h2⟩ := (hI _ _).mp (hf y hy).1
    apply two_sections ht (ha _ hi) (ha _ hj) (hz _ hi) (hz _ hj) h1 h2 hne
    intro a ha b hb hne
    obtain ⟨r,hr,hv,hw⟩ := hl _ hi _ hj _ ha _ hb hne
    exact ⟨r,hr,hv,by omega⟩
  intro i hi
  have h1 : k-3 ≤ (Z i).card := by
    have h2 := hc i hi
    split at h2 <;> omega
  exact h1.trans (card_le_card (fun _ h => mem_filter.mpr (hit i hi _ h)))

end OP3440.Fans.Strong.Paired.Layer.Tower

open OP3440.Fans.Strong.Paired.Layer.Tower in
theorem op3440_exterior_position_sets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 3 ≤ k) (hG : simple_graph_is_k_connected G k)
    {w : V} (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (T : Finset V) (hT : T.Nonempty) (ht : ∀ v ∈ T, v ∉ C.support)
    (hL : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ p : G.Walk a b, p.IsPath ∧ ∀ v ∈ p.support, v ∈ T)
    (n : ℕ) (A : ℕ → Finset V) (ha : ∀ i ≤ n, A i ⊆ T)
    (hc : ∀ i ≤ n, (if i = 0 ∨ i = n then k-1 else k-3) ≤ (A i).card)
    (hd : ∀ i ≤ n, ∃ D : Finset V, D.card ≤ (if i = 0 ∨ i = n then 1 else 3) ∧
      (∀ v ∈ A i, v ∉ D) ∧ ∀ a ∈ A i, ∀ b ∈ T, b ∉ A i → ∀ p : G.Walk a b, p.IsPath →
        (∀ v ∈ p.support, v ∉ C.support) → ∃ v ∈ p.support, v ∈ D)
    (hl : ∀ i ≤ n, ∀ j ≤ n, ∀ a ∈ A i, ∀ b ∈ A j, a ≠ b →
      ∃ r : G.Walk a b, r.IsPath ∧ (∀ v ∈ r.support, v ∈ T) ∧ i ≤ r.length+j) :
    (k-1)*(n+2) < C.length := by
  classical
  have he := SimpleGraph.Walk.length_dropLast_add_one hC.not_nil
  have h2 := OP3440.edge_max (SimpleGraph.Walk.adj_penultimate hC.not_nil) he hC.three_le_length hCmax
  have hr : OP3440.Long C.dropLast := ⟨hC.isPath_dropLast,h2⟩
  have hb := op3440_k_connected_longest_cycle_length_gt G k (by omega) hG C hC hCmax
  have ht' : ∀ v ∈ T, v ∉ C.dropLast.support := by simpa only [OP3440.mem_dl hC] using ht
  have hex : ∀ i, ∃ X, i ≤ n → Section T C.dropLast (A i) X ∧
      (if i = 0 ∨ i = n then k-1 else k-3) ≤ X.card := by
    intro i
    by_cases hi : i ≤ n
    · obtain ⟨D,hD,he',hsep⟩ := hd _ hi
      obtain ⟨X,hX⟩ := choose_section hG hr.1 (by omega) ht' (hc _ hi)
        (D := D) (by split_ifs at * <;> omega) he' (by simpa only [OP3440.mem_dl hC] using hsep)
      exact ⟨X,fun _ => hX⟩
    exact ⟨∅,fun h => (hi h).elim⟩
  choose Z hZ using hex
  rw [← he]
  apply spread hG hk hr (by omega) (fun x Q h => (hCmax x Q h).trans_eq he.symm)
    ht' hT _ A Z ha (fun _ hi => (hZ _ hi).1) (fun _ hi => (hZ _ hi).2) hl
  intro a ha b hb hn
  obtain ⟨p,hp,hp'⟩ := hL _ ha _ hb hn
  exact ⟨p,hp,hp',Nat.zero_le _⟩
