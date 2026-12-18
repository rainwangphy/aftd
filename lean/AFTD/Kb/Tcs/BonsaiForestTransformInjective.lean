import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.BonsaiForestRowsInjective
import AFTD.Kb.Tcs.BonsaiRepeatedForestRigidity
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_forest_transform_injective

Topic: combinatorics   Node: 12b455e846da

Provenance: helper lemma. For OP-3598, arXiv:2612.18870, Conjecture 6.9 and Corollary 7.7, on repeated substitution with fixed background forests.

Equality of the forest transforms for every positive z determines an equal-order induced forest up to an ancestry-preserving bijection.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiRead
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

end
end BonsaiRead

theorem bonsai_forest_transform_injective {n : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    {U V : Finset (Fin n)} (hc : U.card = V.card)
    (he : ∀ z : ℝ, 0 < z → bonsai_forest_transform A U z = bonsai_forest_transform B V z) :
    ∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑V) ∧
      ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y) := by
  exact bonsai_forest_rows_injective hA hB hc (fun m _ => BonsaiRead.read hc he m)
