import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440TwoExteriorSetsCircumference
import AFTD.Kb.Tcs.Op3440TwoFixedPathsLinearIntersection
import AFTD.Kb.Tcs.Op3440ShortCyclesTwoVertexCut
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support

/-!
# op3440_mixed_intersection_two_exterior_sets

Topic: graphs   Node: 6b9f3022ec06

Provenance: original. Related work: Original conditional case for OP-3440, arXiv:2612.14683, Conjecture 1, applying op3440_two_exterior_sets_circumference.

In a finite simple k-connected graph with k ≥ 2 let P and C be any longest simple path and any longest simple cycle. Let D be a set with 3|D| ≤ k. Let T,U lie outside both D and C, with every edge leaving either set going to D or C. For nonnegative integers s ≥ t let |T|=s+1 and |U| ≥ t+1. Inside each of T and U any two distinct vertices have a simple path between them of at least s and t edges respectively. Each x in T and y in U can be joined by a simple path of at least s+t+2 edges avoiding C. Every simple path outside C, D and T has length at most t edges. Then P and C have at least k common vertices.
-/

namespace OP3440.Fans.Strong.Paired
open SimpleGraph SimpleGraph.Walk Finset Rect
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c d u v w x y z : V}
  {P : G.Walk a b} {R : G.Walk c d} {C : G.Walk c c} {m n k s t : ℕ} {T U A B D S : Finset V}

open Linear

lemma one_row (h : Side C T D)
    (hS : ∀ v ∈ P.support, v ∉ S → v ∉ C.support ∧ v ∉ D)
    (hp : P.IsPath) {i : ℕ} (hx : Site P S i x) (hy : Site P S i y) (ht : x ∈ T) : y ∈ T := by
  obtain ⟨p,hp'⟩ := segment_in (S := {v | Site P S i v}) hp hx.mem hy.mem
    (fun _ hv h => h.elim (fun h => hx.between hy hp hv h.1 h.2) (fun h => hy.between hx hp hv h.1 h.2))
  let J := C.support.toFinset ∪ D
  have avoid : ∀ v ∈ p.support, v ∉ J := by
    intro v hv
    have hh : Site P S i v := hp' _ hv
    have ho := hS _ hh.mem hh.out
    simpa only [J,mem_union,List.mem_toFinset,not_or] using ho
  refine stays ?_ p ht avoid
  intro v hv _ w e hw
  exact (h.exits _ hv _ e).resolve_right (fun h => hw (mem_union.mpr (h.imp_left List.mem_toFinset.mpr)))

lemma runs (hp : P.IsPath) (h : Side C T D)
    (hS : ∀ v ∈ P.support, v ∉ S → v ∉ C.support ∧ v ∉ D)
    (hle : t+1 ≤ T.card)
    (hm : ∀ (x y : V) (p : G.Walk x y), p.IsPath →
      (∀ z ∈ p.support, z ∉ C.support ∧ z ∉ D ∧ z ∉ T) → p.length ≤ t) :
    P.length+1 ≤ S.card + (T.card + S.card*(t+1)) := by
  classical
  let X := P.support.toFinset \ S
  let Y := X \ T
  let f := label P S
  let I := Y.image f
  have hsite : ∀ v ∈ X, Site P S (f v) v :=
    fun _ hv => label_site S (List.mem_toFinset.mp (mem_sdiff.mp hv).1) (mem_sdiff.mp hv).2
  have hi : I ⊆ range (S.card+1) := by
    intro j hj
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (label_bound ..))
  have hf : ∀ j ∈ I, (Y.filter fun v => f v = j).card ≤ t+1 := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    have h1 := hsite _ (mem_sdiff.mp hv).1
    obtain ⟨a',b',q,hq⟩ := chart hp h1
    have h2 := hm _ _ q hq.path (by
      intro z hz
      have h3 := (hq.mem _).mp hz
      have ho := hS z h3.mem h3.out
      exact ⟨ho.1,ho.2,fun hzt => (mem_sdiff.mp hv).2 (one_row h hS hp h3 h1 hzt)⟩)
    have hsub : (Y.filter fun w => f w = f v) ⊆ q.support.toFinset := by
      intro w hw
      obtain ⟨hw,he⟩ := mem_filter.mp hw
      apply List.mem_toFinset.mpr
      apply (hq.mem _).mpr
      rw [← he]
      exact hsite _ (mem_sdiff.mp hw).1
    have := card_le_card hsub
    rw [List.toFinset_card_of_nodup hq.path.support_nodup,length_support] at this
    omega
  have hY : Y.card ≤ I.card*(t+1) := by
    have h1 := sum_le_sum hf
    have h2 : Y.filter (fun v => f v ∈ I) = Y :=
      filter_eq_self.mpr fun _ h => mem_image_of_mem _ h
    rw [sum_card_fiberwise_eq_card_filter,h2,sum_const,smul_eq_mul] at h1
    exact h1
  have hX : X.card ≤ T.card + S.card*(t+1) := by
    by_cases he : X ⊆ Y
    · have h0 := card_le_card hi
      rw [card_range] at h0
      have h1 := (card_le_card he).trans (hY.trans (Nat.mul_le_mul_right _ h0))
      rw [Nat.add_mul,one_mul] at h1
      omega
    obtain ⟨v,hv⟩ := sdiff_nonempty.mpr he
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    have hvT : v ∈ T := Classical.byContradiction fun h => hn (mem_sdiff.mpr ⟨hv,h⟩)
    have hnot : f v ∉ I := by
      intro hi'
      obtain ⟨w,hw,heq⟩ := mem_image.mp hi'
      have h2 := hsite _ (mem_sdiff.mp hw).1
      rw [heq] at h2
      exact (mem_sdiff.mp hw).2 (one_row h hS hp (hsite _ hv) h2 hvT)
    have h3 : insert (f v) I ⊆ range (S.card+1) :=
      insert_subset (mem_range.mpr (Nat.lt_succ_of_le (label_bound ..))) hi
    have := card_le_card h3
    rw [card_insert_of_notMem hnot,card_range] at this
    have h4 := hY.trans (Nat.mul_le_mul_right _ (Nat.le_of_succ_le_succ this))
    have : X.card ≤ Y.card + T.card := card_le_card_sdiff_add_card
    omega
  have h1 : P.support.toFinset.card ≤ X.card + S.card := card_le_card_sdiff_add_card
  rw [List.toFinset_card_of_nodup hp.support_nodup,length_support] at h1
  omega
end OP3440.Fans.Strong.Paired

theorem op3440_mixed_intersection_two_exterior_sets {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hmax : ∀ (x : V) (Q : G.Walk x x), Q.IsCycle → Q.length ≤ C.length)
    (D T U : Finset V) (hd : 3*D.card ≤ k)
    (hT : ∀ x ∈ T, x ∉ C.support ∧ x ∉ D ∧
      ∀ y, G.Adj x y → y ∈ T ∨ y ∈ C.support ∨ y ∈ D)
    (hU : ∀ x ∈ U, x ∉ C.support ∧ x ∉ D ∧
      ∀ y, G.Adj x y → y ∈ U ∨ y ∈ C.support ∨ y ∈ D)
    (s t : ℕ) (hs : s+1 = T.card) (ht : t+1 ≤ U.card)
    (hl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ T) ∧ s ≤ p.length)
    (hg : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ U) ∧ t ≤ p.length)
    (hc : ∀ x ∈ T, ∀ y ∈ U,
      ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∉ C.support) ∧ s+t+2 ≤ p.length)
    (hle : t ≤ s)
    (hm : ∀ (x y : V) (p : G.Walk x y), p.IsPath →
      (∀ z ∈ p.support, z ∉ C.support ∧ z ∉ D ∧ z ∉ T) → p.length ≤ t) :
    k ≤ {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
  classical
  by_contra! hn
  let B : Finset V := P.support.toFinset ∩ C.support.toFinset
  let S := B ∪ D
  have heq : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = B.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [B]
  rw [heq] at hn
  have h1 := op3440_two_exterior_sets_circumference G k hk hG C hC hmax D T U (by omega)
    hT hU s t hs.le ht hl hg hc
  have h2 := op3440_longest_cycle_length_le_longest_path_length_add_one G P hPmax C hC
  have hT' : OP3440.Fans.Strong.Paired.Side C T D :=
    ⟨fun _ h => (hT _ h).1,fun _ h => (hT _ h).2.1,fun _ h => (hT _ h).2.2⟩
  have hS : ∀ z ∈ P.support, z ∉ S → z ∉ C.support ∧ z ∉ D := by
    intro z hz h
    exact ⟨fun h' => h (Finset.mem_union_left _ (Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr hz,List.mem_toFinset.mpr h'⟩)),fun h' => h (Finset.mem_union_right _ h')⟩
  have h3 := OP3440.Fans.Strong.Paired.runs hP hT' hS (by omega) hm
  have h4 : S.card+1 ≤ k+D.card := by
    have h0 : S.card ≤ B.card+D.card := Finset.card_union_le _ _
    omega
  have h5 := Nat.mul_le_mul_right (t+2) h4
  have h6 := Nat.mul_le_mul_right (t+2) (show k+D.card ≤ 2*(k-D.card) by omega)
  have h7 := Nat.mul_le_mul_left (k-D.card-1) hle
  have h8 : k-D.card-1+1 = k-D.card := by omega
  nlinarith only [h1,h2,h3,hs,h5,h6,h7,congrArg (fun v => v*t) h8,congrArg (fun v => v*s) h8]
