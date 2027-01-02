import AFTD.Prelude
import AFTD.Kb.Tcs.UlamInsertionVotes
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_order_promotion

Topic: combinatorics   Node: 74f89b2d563e

Provenance: helper lemma. OP-4544, IN-4094. Auxiliary result for ulam_three_anticode on the question in arXiv:2403.02276, Conjecture 1, and arXiv:2612.40620, Section 6. The source papers do not assert this auxiliary claim. See state/campaigns/ulam_three_anticode/promotion.md.

On a family T of words with a distinguished label set Q, take real scores a in [0,1], reference values p in (0,1], and arbitrary real prices w. For every ordered pair i,j of T at distance greater than one on Q, if a(i)>p(i) require (1−p(i))a(j) ≤ p(j)(1−a(i)). Then there are Y contained in X contained in T such that every i in Y has a(i)>p(i) and is within distance one on Q of every member of X, and the sum on T of w times a is at most the sum of w on Y plus the sum of w times p on X outside Y.
-/

open Finset UBound UBallot
open scoped Classical
set_option maxHeartbeats 600000

theorem ulam_order_promotion {n : ℕ} (Q : Pool n) (T : Fam n)
    (a p w : Word n → ℝ) (hp : ∀ i ∈ T, 0 < p i ∧ p i ≤ 1)
    (ha : ∀ i ∈ T, 0 ≤ a i ∧ a i ≤ 1)
    (cost : ∀ i ∈ T, ∀ j ∈ T, 1 < UBound.dist i j Q → p i < a i →
      (1-p i)*a j ≤ p j*(1-a i)) :
    ∃ X ⊆ T, ∃ Y ⊆ X, (∀ i ∈ Y, p i < a i) ∧
      (∀ i ∈ Y, ∀ j ∈ X, UBound.dist i j Q ≤ 1) ∧
      (∑ i ∈ T, w i * a i) ≤ (∑ i ∈ Y, w i) + ∑ i ∈ X \ Y, w i * p i := by
  classical
  let u (i : Word n) := turn (p i) (a i)
  let z (i : Word n) := w i * (changeTo (p i) (a i) - p i)
  have ok (i : Word n) (h : i ∈ T) := basic (hp i h).1 (hp i h).2 (ha i h).1 (ha i h).2
  obtain ⟨t,ht,_,pay⟩ := layer (fun i : ↥T => u i) (fun i => z i) (fun i =>
    ⟨(ok _ i.property).1,(ok _ i.property).2.1⟩)
  change (∑ i : ↥T, u ↑i * z ↑i) ≤ ∑ i : ↥T, if t < u ↑i then z ↑i else 0 at pay
  have bound : (∑ i ∈ T, u i * z i) ≤ ∑ i ∈ T, if t < u i then z i else 0 := by
    rw [← sum_attach, ← sum_attach T (fun i => if t < u i then z i else 0)]
    simpa only [attach_eq_univ] using pay
  let Y := T.filter fun i => t < u i ∧ p i < a i
  let W := T.filter fun i => ¬ t < u i
  have dis : Disjoint Y W := by
    exact disjoint_left.mpr fun _ hy hw => (mem_filter.mp hw).2 (mem_filter.mp hy).2.1
  refine ⟨Y ∪ W,union_subset (filter_subset _ _) (filter_subset _ _),Y,subset_union_left,
    fun i hi => (mem_filter.mp hi).2.2,?_,?_⟩
  · intro i hi j hj
    obtain ⟨it,ut,pa⟩ := mem_filter.mp hi
    by_contra! bad
    have jt : j ∈ T := (union_subset (filter_subset _ _) (filter_subset _ _)) hj
    have h := cost i it j jt bad pa
    have bp : a j < p j := by
      apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (hp i it).2)
      linarith only [h,mul_lt_mul_of_pos_left pa (hp j jt).1]
    have uv : u i ≤ u j := by
      simp only [u,turn,if_pos pa,if_neg bp.not_gt]
      rw [div_le_div_iff₀ (sub_pos.mpr (pa.trans_le (ha i it).2)) (hp j jt).1]
      linarith only [h]
    rcases mem_union.mp hj with hy|hw
    · exact bp.not_gt (mem_filter.mp hy).2.2
    exact (mem_filter.mp hw).2 (ut.trans_le uv)
  · have dif : (Y ∪ W) \ Y = W := by
      ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,disjoint_right.mp dis h⟩⟩
    rw [dif]
    unfold Y W
    rw [sum_filter,sum_filter,← sum_add_distrib]
    calc
      _ = ∑ i ∈ T, (u i * z i + w i * p i) := by
        refine sum_congr rfl fun i hi => ?_
        have e : p i + u i * (changeTo (p i) (a i) - p i) = a i := (ok i hi).2.2
        unfold z
        linear_combination -w i * e
      _ ≤ ∑ i ∈ T, ((if t < u i then z i else 0) + w i * p i) := by
        rw [sum_add_distrib,sum_add_distrib]
        exact add_le_add bound le_rfl
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        simp only [z,changeTo]
        by_cases h : t < u i <;> by_cases k : p i < a i <;> simp [h,k]
        ring
