import AFTD.Prelude
import AFTD.Kb.Tcs.UlamColoredTraceCount
import AFTD.Kb.Tcs.UlamAdaptiveExtension
import AFTD.Kb.Tcs.UlamPeakPolicy
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamInsertionCardBound
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_adaptive_trace_bound

Topic: combinatorics   Node: 1c0704bc370d

Provenance: helper lemma. OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Extend the insertion-branch and paired-level arguments of ulam_cross_extension_deficit using the level slack of OP-2807. See state/campaigns/ulam_three_anticode/rank-game.md.

In the setting of the p-bonus insertion recursion, take any nonnegative integer score V satisfying UGapMark.Policy p. Fix a coloring of a set S of anchors among n labels using p+1 colors. Suppose all members of F agree with one prescribed order on S. Then V(F,S) is at most the sum over all full colorings extending the given one of the number of distinct tuples of orders on the separate color classes attained by F.
-/

open Finset UBound

namespace UPlayTrace

variable {n p : ℕ}

lemma chosen {S : Pool n} (c : Paint n p) (x : Fin n) (F : Fam n) (a : Word n)
    (af : ∀ f ∈ F, Same f a S) (ne : F.Nonempty) :
    (F.image (fun f => rk f S x)).card + p ≤
      ((slots c S).filter fun v => ∃ f ∈ F, rk f (part c S v.1) x = v.2).card := by
  classical
  let P (f : Word n) := S.filter fun y => pos f y < pos f x
  let A := F.image P
  let W := (slots c S).filter fun v => ∃ f ∈ F, rk f (part c S v.1) x = v.2
  have chain (U : Pool n) (hu : U ∈ A) (V : Pool n) (hv : V ∈ A) :
      U ⊆ V ∨ V ⊆ U := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
    by_cases h : P f ⊆ P g
    · exact Or.inl h
    obtain ⟨y,yf,yg⟩ := not_subset.mp h
    obtain ⟨ys,yp⟩ := mem_filter.mp yf
    have gy : pos g x ≤ pos g y := not_lt.mp fun e => yg (mem_filter.mpr ⟨ys,e⟩)
    refine Or.inr (fun z hz => ?_)
    obtain ⟨zs,zp⟩ := mem_filter.mp hz
    have zy := (af g hg z zs y ys).mp (zp.trans_le gy)
    exact mem_filter.mpr ⟨zs, ((af f hf z zs y ys).mpr zy).trans yp⟩
  have bound := chain_card univ A c (fun _ _ _ _ => mem_univ _) chain (ne.image P)
  rw [card_univ, Fintype.card_fin] at bound
  have size : (F.image (fun f => rk f S x)).card ≤ A.card := by
    apply card_le_card_of_surjOn (fun U : Pool n => U.card)
    intro k hk
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hk
    exact ⟨P f,mem_image_of_mem P hf,rfl⟩
  have count (i : Fin (p+1)) (_ : i ∈ univ) :
      (A.image (fun U => (U.filter fun y => c y = i).card)).card ≤
        (W.filter fun v => v.1 = i).card := by
    apply card_le_card_of_surjOn (fun v : Fin (p+1) × ℕ => v.2)
    intro k hk
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hk
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
    have e : rk f (part c S i) x = ((P f).filter fun y => c y = i).card := by
      unfold rk
      apply congrArg Finset.card
      ext y
      simp only [part, P, mem_filter]
      tauto
    refine ⟨(i, rk f (part c S i) x), mem_filter.mpr ⟨?_,rfl⟩,e⟩
    exact mem_filter.mpr ⟨mem_slots.mpr (UPacket.rk_bound f (part c S i) x), f,hf,rfl⟩
  have total : (∑ i : Fin (p+1), (W.filter fun v => v.1 = i).card) = W.card :=
    (sum_card_fiberwise_eq_card_filter W univ Prod.fst).trans
      (congrArg card (filter_true_of_mem (fun _ _ => mem_univ _)))
  have h := (sum_le_sum count).trans_eq total
  have joint : A.card + (p+1) ≤ 1 + W.card := bound.trans (Nat.add_le_add_left h 1)
  change (F.image (fun f => rk f S x)).card + p ≤ W.card
  omega

end UPlayTrace

open Finset UBound UGapMark
namespace UPlayTrace
variable {n p : ℕ}

lemma covering {V : Fam n → Pool n → ℕ} (pol : Policy p V) {S : Pool n}
    (c : Paint n p) (x : Fin n) (F : Fam n) (a : Word n) (af : ∀ f ∈ F, Same f a S)
    (cost : Fin (p+1) × ℕ → ℕ)
    (pay : ∀ f ∈ F, ∀ i : Fin (p+1),
      branches V F S x (rk f S x) ≤ cost (i, rk f (part c S i) x))
    (j : ℕ) (hj : j < S.card+1) :
    (∑ u ∈ range (S.card+1), branches V F S x u) + p * branches V F S x j ≤
      ∑ v ∈ slots c S, cost v := by
  classical
  let A := branches V F S x
  let U := range (S.card+1)
  let T := slots c S
  let L := U.sup A + T.sup cost
  have ca (u) (hu : u ∈ U) : A u ≤ L :=
    (Finset.le_sup (f:=A) hu).trans (Nat.le_add_right _ _)
  have cb (v) (hv : v ∈ T) : cost v ≤ L :=
    (Finset.le_sup (f:=cost) hv).trans (Nat.le_add_left _ _)
  let X (t : ℕ) := U.filter fun u => t < A u
  let Y (t : ℕ) := T.filter fun v => t < cost v
  let layer (t : ℕ) := (X t).card + p * (if t < A j then 1 else 0)
  have count (k : ℕ) (hk : k ≤ L) : (∑ t ∈ range L, if t < k then 1 else 0) = k := by
    have e : ((range L).filter fun t => t < k) = range k := by
      ext t
      simp only [mem_filter, mem_range]
      omega
    rw [← card_filter, e, card_range]
  have lhs : (∑ t ∈ range L, layer t) = (∑ u ∈ U, A u) + p * A j := by
    simp only [layer, X, card_filter, sum_add_distrib]
    rw [sum_comm, ← mul_sum, count _ (ca j (mem_range.mpr hj))]
    exact congrArg (· + p * A j) (sum_congr rfl fun u hu => count _ (ca u hu))
  have rhs : (∑ t ∈ range L, (Y t).card) = ∑ v ∈ T, cost v := by
    simp only [Y, card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun v hv => count _ (cb v hv)
  have point (t : ℕ) : layer t ≤ (Y t).card := by
    by_cases ne : (X t).Nonempty
    · obtain ⟨H, hf, hn, hi, ih⟩ := UGapMark.support (F:=F) (S:=S) (x:=x) pol ne
        (fun u hu => Nat.zero_lt_of_lt (show t < A u from (mem_filter.mp hu).2))
      have top : layer t ≤ (X t).card + p := by
        unfold layer
        split <;> simp
      apply (top.trans (Nat.add_le_add_right (card_le_card ih) p)).trans
      apply (chosen c x H a (fun f h => af f (hf h)) hn).trans
      apply card_le_card
      rintro ⟨i,k⟩ hv
      obtain ⟨hs,f,hm,he⟩ := mem_filter.mp hv
      change rk f (part c S i) x = k at he
      subst k
      have lt : t < A (rk f S x) := (mem_filter.mp (hi f hm)).2
      exact mem_filter.mpr ⟨hs, lt.trans_le (pay f (hf hm) i)⟩
    · have low : ¬ t < A j := fun h => ne ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,h⟩⟩
      simp [layer,low,not_nonempty_iff_eq_empty.mp ne]
  change (∑ u ∈ U, A u) + p * A j ≤ ∑ v ∈ T, cost v
  rw [← lhs, ← rhs]
  exact sum_le_sum fun t _ => point t

end UPlayTrace

open Finset UBound UGapMark
namespace UPlayTrace
open scoped Classical
set_option maxHeartbeats 1000000
variable {n p : ℕ} {V : Fam n → Pool n → ℕ}

lemma lower (pol : Policy p V) (k : ℕ) (S : Pool n) (sz : S.card + k = n)
    (c : Paint n p) (F : Fam n) (a : Word n) (af : ∀ f ∈ F, Same f a S) :
    V F S ≤ (shadow c S F).card := by
  induction k generalizing S c F a with
  | zero =>
    have hs : S = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin]; omega)
    subst S
    by_cases h : F.Nonempty
    · obtain ⟨f,hf⟩ := h
      have le := cap pol 0 univ (by simp) a F af
      rw [Nat.descFactorial_zero] at le
      exact le.trans (card_pos.mpr ⟨_,mem_shadow.mpr ⟨c,fun _ _ => rfl,f,hf,rfl⟩⟩)
    rw [not_nonempty_iff_eq_empty.mp h,pol.2.1]
    exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨x,hx,step⟩ := pol.2.2 S (by omega)
    obtain ⟨j,hj,le⟩ := step F
    have eq : (insert x S).card + k = n := by rw [card_insert_of_notMem hx]; omega
    rw [mass c S hx F]
    apply le.trans
    apply covering pol c x F a af _ _ j hj
    intro f hf i
    have fs : f ∈ slice F S x (rk f S x) := mem_filter.mpr ⟨hf,rfl⟩
    refine (ih _ eq (Function.update c x i) _ f (fun g hg => fixed af fs hg)).trans
      (card_le_card (UPlayTrace.mono ?_))
    intro g hg
    have same := fixed af fs hg
    refine mem_filter.mpr ⟨(mem_filter.mp hg).1,?_⟩
    change rk g (part c S i) x = rk f (part c S i) x
    unfold rk
    apply congrArg Finset.card
    apply filter_congr
    intro y hy
    exact same y (mem_insert_of_mem (mem_filter.mp hy).1) x (mem_insert_self _ _)

end UPlayTrace
open UPlayTrace

theorem ulam_adaptive_trace_bound {n p : ℕ} {V : Fam n → Pool n → ℕ}
    (pol : Policy p V) (c : Paint n p) (S : Pool n) (F : Fam n)
    (a : Word n) (af : ∀ f ∈ F, Same f a S) :
    V F S ≤ (shadow c S F).card := by
  have le := card_le_univ S
  rw [Fintype.card_fin] at le
  exact lower pol (n-S.card) S (by omega) c F a af
