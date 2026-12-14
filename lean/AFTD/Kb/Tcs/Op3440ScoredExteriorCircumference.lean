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
import AFTD.Kb.Tcs.Op3440FilteredCyclicCharge
import AFTD.Kb.Tcs.Op3440LayerInterpolation
import AFTD.Kb.Tcs.Op3440LayerBudget
import AFTD.Kb.Tcs.Op3440HeightSum
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Support

/-!
# op3440_scored_exterior_circumference

Topic: graphs   Node: b6df428fba42

Provenance: helper lemma. For OP-3440, arXiv:2612.14683, Conjecture 1. Extend op3440_mixed_intersection_graded_set to arbitrary integral endpoint scores.

In a finite k-connected simple graph for k≥2 let C be a longest cycle and T any set outside C. Let s,h,n be nonnegative integers with 2≤n≤|T| and s+2h+2≤2n. Give vertices nonnegative integer scores W. For each i from 0 through h−1 at least n vertices of T have score above i. Each pair of distinct vertices x,y of T admits a simple path within T of length at least s+W(x)+W(y). Then the length of C plus twice the sum over these i of the smaller of k and the number of vertices of T with score at most i is at least (s+2h+2)k.
-/

namespace OP3440.Fans.Strong.Paired.Layer.Tower
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V]
  {a b c d u v w x y z : V} {R : G.Walk c d} {C : G.Walk c c} {P : G.Walk a b}
  {s k n m h t l : ℕ} {T A B D X Y : Finset V} {f g j : V → V} {W : V → ℕ}


lemma max_score (ht : ∀ v ∈ T, v ∉ R.support) (hl : Scores G T W s)
    (he : Duo T R x y a b) (h : ℕ) (F : ℕ → ℕ)
    (hf' : ∀ i, F i ≤ 2 ∧ (1 ≤ F i → ∃ u, Solo T R x y u ∧ i < W u) ∧
      (2 ≤ F i → ∃ a b, Duo T R x y a b ∧ i < min (W a) (W b))) :
    Jump R x y (s+∑ i ∈ range h, F i) := by
  classical
  let U := univ.filter (Solo T R x y)
  let D := (univ : Finset (V × V)).filter (fun z => Duo T R x y z.1 z.2)
  have ha : a ∈ U := by
    obtain ⟨p,_,hp,_⟩ := he
    exact mem_filter.mpr ⟨mem_univ _,x,.inl rfl,p,hp⟩
  have hab : (a,b) ∈ D := mem_filter.mpr ⟨mem_univ _,he⟩
  obtain ⟨u,hu,hm⟩ := exists_max_image U W ⟨a,ha⟩
  obtain ⟨⟨v,w⟩,hv,hn⟩ := exists_max_image D (fun z => min (W z.1) (W z.2)) ⟨(a,b),hab⟩
  have hs : Solo T R x y u := (mem_filter.mp hu).2
  have hd : Duo T R x y v w := (mem_filter.mp hv).2
  apply combined ht hl hs hd
  apply le_trans (b := min (W u) h + min (min (W v) (W w)) h) _ (by omega)
  refine op3440_height_sum h _ _ (min_le_right _ _) (min_le_right _ _) F
    (fun i _ => (hf' i).1) ?_ ?_
  · intro i hi h1
    obtain ⟨z,hz,hz'⟩ := (hf' i).2.1 h1
    exact lt_min (lt_of_lt_of_le hz' (hm z (mem_filter.mpr ⟨mem_univ _,hz⟩))) (mem_range.mp hi)
  intro i hi h1
  obtain ⟨a,b,hab',hz⟩ := (hf' i).2.2 h1
  exact lt_min (lt_of_lt_of_le hz (hn (a,b) (mem_filter.mpr ⟨mem_univ _,hab'⟩))) (mem_range.mp hi)

lemma collect (ht : ∀ v ∈ T, v ∉ R.support) (hl : Scores G T W s)
    (hx : x ∈ R.support) (hy : j x ∈ R.support)
    (hf : ∀ z, Stops T ∅ R z x → Stops T ∅ R z (j x) → False)
    (g : ℕ → V → V) (hg : ∀ i, x ∈ high T R W i → j x ∈ high T R W i →
      ∀ z, Stops (tier T W i) (T \ tier T W i) R z x →
        Stops (tier T W i) (T \ tier T W i) R z (j x) → g i x = g i (j x))
    (X : Finset V) (h : ℕ) :
    Jump R x (j x) (s+∑ i ∈ range h, fee X (high T R W i) (g i) j x) := by
  classical
  obtain ⟨a,-,b,-,he⟩ := duo_of_switch ht (Subset.refl T) hx hy
    (by simpa using hf)
  exact max_score ht hl he h _ (fun i => available (X := X) ht hx hy i (hg i))

lemma switch_size (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (ht : ∀ v ∈ T, v ∉ R.support) (hk' : 2 ≤ k) (ha : 2 ≤ T.card)
    (hX : X = Gates T ∅ R)
    (hf : ∀ x ∈ X, Stops T ∅ R (f x) x)
    (hj : ∀ x ∈ X, j x ∈ X ∧ ∀ y ∈ X, span R x (j x) ≤ span R x y) :
    2 ≤ (switches X X f j).card := by
  subst X
  let X := Gates T ∅ R
  have h1 : 2 ≤ (X.image f).card := by
    by_contra! h
    have hl : (X.image f).card < k-(∅ : Finset V).card := by simp; omega
    have h2 : T ⊆ X.image f := cover hG hr hk (fun _ _ => notMem_empty _) hl
      (fun x hx _ p hp => ⟨f x,hf _ hx _ hp,mem_image_of_mem _ hx⟩)
    have := card_le_card h2
    omega
  have h2 : ∀ x ∈ X, ∃ z ∈ X, z ∉ X ∨ f x ≠ f z := by
    intro x hx
    by_contra! h
    have hi : X.image f ⊆ {f x} := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact mem_singleton.mpr (h _ hz).2.symm
    have := card_le_card hi
    rw [card_singleton] at this
    omega
  exact h1.trans (switch_count (fun _ hx => (gate_iff.mp hx).1) f j (Subset.refl X) hj h2)


lemma per_level (hG : simple_graph_is_k_connected G k) (hr : R.IsPath) (hk : k ≤ R.length+1)
    (ht : ∀ v ∈ T, v ∉ R.support) (hk' : 2 ≤ k)
    (hX : X = Gates T ∅ R) (hY : Y = Gates A (T \ A) R) (ha : A ⊆ T)
    (han : 2 ≤ n) (hat : n ≤ A.card) (hsize : 2 ≤ X.card)
    (hf : ∀ x ∈ X, Stops T ∅ R (f x) x)
    (hg : ∀ x ∈ Y, Stops A (T \ A) R (g x) x)
    (hg' : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z, Stops A (T \ A) R z x →
      Stops A (T \ A) R z y → g x = g y)
    (hj : ∀ x ∈ X, j x ∈ X ∧ ∀ y ∈ X, span R x (j x) ≤ span R x y)
    (hi : Set.InjOn j ↑X) :
    2*n*(k-(T \ A).card) ≤ n * (∑ x ∈ switches X X f j, fee X Y g j x) +
      2*(X.card-(switches X X f j).card) := by
  classical
  subst X Y
  let X := Gates T ∅ R
  let Y := Gates A (T \ A) R
  let B := switches X X f j
  let D := switches X Y g j
  have hb : B ⊆ X := filter_subset _ _
  have hd : D ⊆ Y := filter_subset _ _
  have hR : ∀ x ∈ X, x ∈ R.support := fun _ h => (gate_iff.mp h).1
  have hy : Y ⊆ X := by
    intro x hx
    obtain ⟨a,_,p,hp⟩ := reach ht ha hx
    exact gate_iff.mpr ⟨hp.stop,a,p,hp.outer⟩
  have he (x) (hx : x ∈ X) (hn : x ∉ B) : f x = f (j x) := by
    by_contra ne
    exact hn (mem_filter.mpr ⟨hx,.inr ne⟩)
  have hs (x) (hx : x ∈ X) (hn : x ∉ B) : Stops T ∅ R (f x) (j x) := by
    rw [he x hx hn]
    exact hf _ (hj _ hx).1
  have heq (x) (hx : x ∈ X) (hn : x ∉ B) : (x ∈ Y ↔ j x ∈ Y) :=
    ⟨fun h => same_gate ht ha h (hj _ hx).1 (hf x hx) (hs x hx hn),
     fun h => same_gate ht ha h hx (hs x hx hn) (hf x hx)⟩
  have ht0 {x z : V} (hz : Stops T ∅ R z x) : Stops A (T \ A) R z x :=
    fun _ p h => hz p ⟨ha h.1,h.2.1,fun _ _ => notMem_empty _⟩
  have hdb : D ⊆ B := by
    intro x hx
    obtain ⟨hx',h1⟩ := mem_filter.mp hx
    have hxX := hy hx'
    by_contra hn
    have hjY := (heq _ hxX hn).mp hx'
    exact (h1.resolve_left (not_not.mpr hjY))
      (hg' x hx' _ hjY _ (ht0 (hf x hxX)) (ht0 (hs _ hxX hn)))
  have H := op3440_filtered_cyclic_charge X Y B D j hy hb hd hdb (fun _ h => (hj _ h).1) hi heq
  let p := ∑ x ∈ B, fee X Y g j x
  change 2*D.card ≤ p ∧ Y.card+D.card ≤ p+(X.card-B.card) at H
  apply op3440_layer_interpolation n _ Y.card D.card _ p han H.1 H.2
  · intro h
    exact price hG hr hk (fun _ h h' => (mem_sdiff.mp h').2 h)
      (fun _ h => ht _ (ha h)) han hat hR hy hsize (.inr h) hg hj
  intro hl
  by_cases hh : ∀ x ∈ Y, ∃ z ∈ X, z ∉ Y ∨ g x ≠ g z
  · left
    have hD := switch_count hR g j hy hj hh
    have hn : Y.Nonempty := by
      by_contra h
      have hc : A ⊆ ∅ := cover hG hr hk (D := T \ A)
        (fun _ h h' => (mem_sdiff.mp h').2 h) (by simpa using hl)
        (fun x hx => (h ⟨x,hx⟩).elim)
      have := card_le_card hc
      rw [card_empty] at this
      omega
    exact (card_pos.mpr (hn.image g)).trans_le hD
  push Not at hh
  obtain ⟨x,hx,he'⟩ := hh
  have hYX : Y = X := Subset.antisymm hy (fun z hz => (he' z hz).1)
  have hB : 2 ≤ B.card := switch_size hG hr hk ht hk'
    (han.trans (hat.trans (card_le_card ha))) rfl hf hj
  have hcard := congrArg Finset.card hYX
  have hbc := card_le_card hb
  right
  omega


lemma circumference (hG : simple_graph_is_k_connected G k) (hr : Long R) (hk : k ≤ R.length+1)
    (hk' : 2 ≤ k) (hm : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ R.length+1)
    (ht : ∀ v ∈ T, v ∉ R.support) (hl : Scores G T W s)
    (hn : 2 ≤ n) (hn' : n ≤ T.card) (hs : s+2*h+2 ≤ 2*n)
    (ha : ∀ i ∈ range h, n ≤ (tier T W i).card) :
    (s+2*h+2)*k ≤ R.length+1 + 2*∑ i ∈ range h, min k (T \ tier T W i).card := by
  classical
  let X := Gates T ∅ R
  have hX : ∀ x ∈ X, x ∈ R.support := fun _ hx => (gate_iff.mp hx).1
  obtain ⟨f,hf,hf'⟩ := labels T ∅ R
  choose g hg hg' using fun i => labels (tier T W i) (T \ tier T W i) R
  have hsX : 2 ≤ X.card := by
    have hi : Strong.Gates T R ⊆ X := by
      intro x hx
      obtain ⟨hx,v,p,hp⟩ := Strong.gate_iff.mp hx
      exact gate_iff.mpr ⟨hx,v,p,hp.1,hp.2,fun w _ => notMem_empty _⟩
    exact hk'.trans ((gate_size hG hr.1 hk ht (card_pos.mp (by omega))).trans (card_le_card hi))
  obtain ⟨j,hj,he,hi⟩ := next_map hX hsX
  let B := switches X X f j
  let F := fun i => fee X (high T R W i) (g i) j
  have hB : B ⊆ X := filter_subset _ _
  have h0 : n*k ≤ X.card+B.card*(n-1) := by
    have h1 := price hG hr.1 hk (D := ∅) (fun w _ => notMem_empty _) ht hn hn' hX
      (Subset.refl _) hsX (.inr (by simpa using hk')) hf hj
    simpa only [card_empty,Nat.sub_zero] using h1
  let p := fun i => ∑ x ∈ B, F i x
  refine op3440_layer_budget n s h X.card B.card k _ _ p hn hs (card_le_card hB) h0 ?_ ?_
  · intro i hi'
    have h1 := per_level hG hr.1 hk ht hk' rfl rfl (filter_subset _ _)
      hn (ha i hi') hsX hf (hg i) (hg' i) hj hi
    rw [show k - min k (T \ tier T W i).card = k - (T \ tier T W i).card by omega]
    exact h1
  let cost := fun x => 2 + (if x ∈ B then s+∑ i ∈ range h, F i x else 0)
  have hcost : ∑ x ∈ X, cost x ≤ R.length+1 := by
    apply span_count hX
    intro x hx y hy
    apply le_trans _ ((hj x hx).2 y hy)
    have hx' := (hj x hx).1
    unfold cost
    split
    next hbx =>
      have hne := (mem_filter.mp hbx).2.resolve_left (not_not.mpr hx')
      have h1 := collect ht hl (hX _ hx) (hX _ hx')
        (fun z h1 h2 => hne (hf' _ hx _ hx' z h1 h2)) g
        (fun i h1 h2 => hg' i _ h1 _ h2) X h
      rw [Nat.add_comm]
      exact span_jump hr hm (hX _ hx) (hX _ hx') (he _ hx) h1
    have hL : Linked G T 0 := by
      intro u hu v hv he
      obtain ⟨p,hp,hw,-⟩ := hl _ hu _ hv he
      exact ⟨p,hp,hw,Nat.zero_le _⟩
    exact span_jump hr hm (hX _ hx) (hX _ hx') (he _ hx)
      (short_jump ht hL (to_gate hx) (to_gate hx') (he _ hx))
  have hEq : X.filter (fun x => x ∈ B) = B := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hB h,h⟩⟩
  unfold cost at hcost
  rw [sum_add_distrib,← sum_filter,hEq,sum_add_distrib,sum_comm (s := B),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hcost
  rw [Nat.mul_comm 2 X.card,Nat.mul_comm s B.card,Nat.add_assoc]
  exact hcost

end OP3440.Fans.Strong.Paired.Layer.Tower

open Finset in
theorem op3440_scored_exterior_circumference {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {w : V} (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (T : Finset V) (ht : ∀ v ∈ T, v ∉ C.support)
    (W : V → ℕ) (s h n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ T.card) (hs : s+2*h+2 ≤ 2*n)
    (ha : ∀ i ∈ range h, n ≤ (T.filter fun v => i < W v).card)
    (hl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ T) ∧ s + W x + W y ≤ p.length) :
    (s+2*h+2)*k ≤ C.length + 2*∑ i ∈ range h, min k (T \ T.filter (fun v => i < W v)).card := by
  have h1 := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hCmax
  have he := SimpleGraph.Walk.length_dropLast_add_one hC.not_nil
  have hr := OP3440.edge_max (SimpleGraph.Walk.adj_penultimate hC.not_nil) he (by omega) hCmax
  have ht' : ∀ v ∈ T, v ∉ C.dropLast.support := by simpa only [OP3440.mem_dl hC] using ht
  have hsize := OP3440.Fans.Strong.Paired.Layer.Tower.circumference (R := C.dropLast)
    (s := s) (W := W) (h := h) hG ⟨hC.isPath_dropLast,hr⟩ (by omega) hk
    (fun x Q h => (hCmax x Q h).trans_eq he.symm) ht' hl hn hn' hs ha
  rw [he] at hsize
  exact hsize
