import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainRoundMoment

/-!
# balanced_chain_half_moment

Topic: combinatorics   Node: c0dcb1116918

Provenance: helper lemma. OP-4444, arXiv:2612.39219 §§2, 6 and 7. Helper for balanced_chain_projection_product and the size question balanced_chain_quadratic.

For any b subsets indexed by Fin b of the set of pairs consisting of an index in Fin p and a Boolean, there exists a p-element set Y for which the sum over the b subsets of the fourth powers of twice their intersection size with Y minus their size is at most 64 times b times the square of min(b,p).
-/

open Finset
set_option maxHeartbeats 1300000 in

theorem balanced_chain_half_moment {p b : ℕ}
    (B : Fin b → Finset (Fin p × Bool)) :
    ∃ Y : Finset (Fin p × Bool), Y.card = p ∧
      ∑ j, (2 * ((Y ∩ B j).card : ℝ) - (B j).card)^4 ≤
        64 * (b : ℝ) * (min b p : ℕ)^2 := by
  classical
  let w (j : Fin b) (i : Fin p) (t : Bool) : ℝ := if (i,t) ∈ B j then 1 else 0
  let v (j : Fin b) (i : Fin p) := w j i true - w j i false
  have hv (j i) : |v j i| ≤ 1 := by
    unfold v w
    split_ifs <;> norm_num
  obtain ⟨y,hy,hs⟩ := balanced_chain_round_moment v hv
  let g (i : Fin p) := (i,decide (y i = 1))
  let Y := univ.image g
  have hg : Function.Injective g := fun i k eq => congrArg Prod.fst eq
  refine ⟨Y, by unfold Y; rw [card_image_of_injective _ hg]; simp, ?_⟩
  have eq (j : Fin b) : 2 * ((Y ∩ B j).card : ℝ) - (B j).card = ∑ i, v j i * y i := by
    have c : ((Y ∩ B j).card : ℝ) = ∑ i, w j i (g i).2 := by
      calc
        _ = ∑ x ∈ Y, if x ∈ B j then (1 : ℝ) else 0 := by
          rw [← sum_filter,show Y.filter (· ∈ B j) = Y ∩ B j by ext; simp]
          simp
        _ = _ := by unfold Y; rw [sum_image hg.injOn]
    have d : ((B j).card : ℝ) = ∑ i, (w j i true + w j i false) := by
      calc
        _ = ∑ x : Fin p × Bool, if x ∈ B j then (1 : ℝ) else 0 := by simp
        _ = _ := by rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool,w]
    rw [c,d,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (hy i) with h|h
    · simp [g,h,v]; ring
    · norm_num [g,h,v]; ring
  simp_rw [eq]
  exact hs
