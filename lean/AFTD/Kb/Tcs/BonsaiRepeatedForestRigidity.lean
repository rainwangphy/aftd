import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiRootCopyEstimate
import AFTD.Kb.Tcs.BonsaiPowerIntegralRigidity
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.BonsaiRootCopies
import AFTD.Kb.Tcs.BonsaiForestRowsInjective
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_repeated_forest_rigidity

Topic: combinatorics   Node: f595b804858e

Provenance: original. Related work: OP-3598. Partial result on arXiv:2612.18870 Conjecture 6.9 using Corollary 7.7, and the factorization method of arXiv:2302.08394 Theorem 9. Experiment 66167.

Let n be a natural number, A and B inclusive rooted ancestor orders on Fin n, and U and V finite subsets of Fin n with equal cardinality. Suppose that for every natural lower bound L there exist natural numbers k and N with L ≤ k and two relations R and T on Fin N such that bonsai_root_copies A U k R and bonsai_root_copies B V k T hold and the mth bonsai_hook_moment of R equals that of T for every natural m satisfying 0 ≤ m ≤ N. Thus each relation is formed by placing one root above k disjoint copies of the corresponding forest. Then there exists a function f from Fin n to Fin n that maps U bijectively onto V and satisfies A x y if and only if B (f x) (f y) for all x and y in U.
-/

namespace BonsaiRepeated
open Polynomial Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {U V : Finset (Fin n)}

private def num (A : Fin n → Fin n → Prop) (U S : Finset (Fin n)) :=
  (U.filter fun x => ∀ y ∈ S, ¬ A x y).card

private def part (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) (j : ℕ) : Polynomial ℝ :=
  ∑ S ∈ U.powerset, if num A U S = j then X^S.card else 0

private theorem transpose (A : Fin n → Fin n → Prop) (U : Finset (Fin n))
    (z : ℝ) (j : ℕ) (hj : j ≤ U.card) :
    (part A U j).eval z = (bonsai_forest_transform A U z).coeff (U.card-j) := by
  rw [part,eval_finsetSum,bonsai_forest_transform,finsetSum_coeff]
  refine sum_congr rfl fun S _ => ?_
  have c : (U.filter fun x => ∃ y ∈ S, A x y).card + num A U S = U.card := by
    simpa [num] using card_filter_add_card_filter_not (s:=U) (fun x => ∃ y ∈ S, A x y)
  rw [coeff_C_mul_X_pow]
  split_ifs <;> first | omega | simp

private theorem coeff (A : Fin n → Fin n → Prop) (U : Finset (Fin n))
    (m j : ℕ) : ((bonsai_forest_row A U m).coeff j : ℝ) = (part A U j).coeff m := by
  rw [bonsai_forest_row,powersetCard_eq_filter,finsetSum_coeff,Int.cast_sum,sum_filter,
    part,finsetSum_coeff]
  refine sum_congr rfl fun S _ => ?_
  change (if S.card = m then (((X : Polynomial ℤ)^(num A U S)).coeff j : ℝ) else 0) = _
  by_cases h : num A U S = j <;> by_cases e : S.card = m <;>
    simp [h,e,coeff_X_pow,Ne.symm]

private theorem read {A B : Fin n → Fin n → Prop} {U V : Finset (Fin n)} (hc : U.card = V.card)
    (h : ∀ z : ℝ, 0 < z → bonsai_forest_transform A U z = bonsai_forest_transform B V z)
    (m : ℕ) : bonsai_forest_row A U m = bonsai_forest_row B V m := by
  apply Polynomial.ext
  intro j
  have e : part A U j = part B V j := by
    by_cases hj : j ≤ U.card
    · apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.Ioi_infinite (0:ℝ)).mono ?_
      intro z hz
      rw [Set.mem_setOf_eq,transpose _ _ _ _ hj,transpose _ _ _ _ (hc ▸ hj),h _ hz,hc]
    · have none (C : Fin n → Fin n → Prop) (W : Finset (Fin n)) (t : W.card < j) :
          part C W j = 0 := by
        apply sum_eq_zero
        intro S _
        have b : num C W S ≤ W.card := card_filter_le _ _
        exact if_neg (by omega)
      rw [none A U (by omega),none B V (by omega)]
  have r := coeff A U m j
  rw [e,← coeff] at r
  exact_mod_cast r

private theorem pos (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) {z : ℝ} (hz : 0 < z)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ (bonsai_forest_transform A U z).eval x := by
  have hx' := hx.1
  rw [bonsai_forest_transform,eval_finsetSum]
  apply le_trans _ (single_le_sum (fun S _ => by
    rw [eval_mul,eval_C,eval_pow,eval_X]; positivity) (mem_powerset.mpr (empty_subset _)))
  simp

private theorem mono (A : Fin n → Fin n → Prop) (U : Finset (Fin n)) {z : ℝ} (hz : 0 < z) :
    MonotoneOn (fun x => (bonsai_forest_transform A U z).eval x) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy e
  simp only [bonsai_forest_transform,eval_finsetSum]
  refine sum_le_sum fun S _ => ?_
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 e _) (by positivity)

private theorem result {n : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U V : Finset (Fin n)} (hc : U.card = V.card)
    (he : ∀ L : ℕ, ∃ k N : ℕ, L ≤ k ∧ ∃ R T : Fin N → Fin N → Prop,
      bonsai_root_copies A U k R ∧ bonsai_root_copies B V k T ∧
      ∀ m : ℕ, m ≤ N → bonsai_hook_moment R m = bonsai_hook_moment T m) :
    ∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑V) ∧
      ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y) := by
  refine bonsai_forest_rows_injective hA hB hc (fun m _ => read hc ?_ m)
  intro z hz
  let c : ℝ := (U.card+1:ℝ)*(1+z)^U.card
  apply bonsai_power_integral_rigidity _ _ c (pos A U hz) (pos B V hz) (mono A U hz) (mono B V hz)
  intro L
  obtain ⟨k,N,hk,R,T,hr,ht,h⟩ := he L
  refine ⟨k,hk,?_⟩
  have a := bonsai_root_copy_estimate hr hz
  have b := bonsai_root_copy_estimate ht hz
  dsimp only at a b
  have eq : (∑ m ∈ range (N+1), z^m * (bonsai_hook_moment R m : ℝ)) =
      (∑ m ∈ range (N+1), z^m * (bonsai_hook_moment T m : ℝ)) := by
    refine sum_congr rfl fun m hm => ?_
    rw [h _ (Nat.lt_succ_iff.mp (mem_range.mp hm))]
  rw [eq] at a
  rw [← hc] at b
  have bound : (N:ℝ)*(1+z)^U.card ≤ c*(k+1) := by
    unfold c
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [hr.2.1]
    push_cast
    nlinarith
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ 1+z from by linarith))
  rw [← abs_of_pos (show 0 < 1+z by positivity),← abs_mul,abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,bound]
end
end BonsaiRepeated

theorem bonsai_repeated_forest_rigidity {n : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U V : Finset (Fin n)} (hc : U.card = V.card)
    (he : ∀ L : ℕ, ∃ k N : ℕ, L ≤ k ∧ ∃ R T : Fin N → Fin N → Prop,
      bonsai_root_copies A U k R ∧ bonsai_root_copies B V k T ∧
      ∀ m : ℕ, m ≤ N → bonsai_hook_moment R m = bonsai_hook_moment T m) :
    ∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑V) ∧
      ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y) := by
  exact BonsaiRepeated.result hA hB hc he
