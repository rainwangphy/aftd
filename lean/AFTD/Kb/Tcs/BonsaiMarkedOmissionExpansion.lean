import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiBoundedBranchWindow
import AFTD.Kb.Tcs.BonsaiForestOmissions
import AFTD.Kb.Tcs.BonsaiOmissionIntegral

/-!
# bonsai_marked_omission_expansion

Topic: combinatorics   Node: 05bd354cc935

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. IN-2257. A step toward recovering all small descendant trees across a gap in subtree sizes, extending bonsai_bounded_branch_window. Experiment 66751.

In the omission integral of the induced forest U with c additional represented vertices and an extra root, each sample S contributes t to the number of omitted vertices, divided by c plus the size of its inclusive ancestor union within U plus one.
-/

open Polynomial Finset BonsaiBoundedRoot

theorem bonsai_marked_omission_expansion {n : ℕ} (A : Fin n → Fin n → Prop)
    (U : Finset (Fin n)) (c : ℕ) :
    bonsai_omission_integral (c+U.card+1) (bonsai_forest_omissions A U) =
      ∑ S ∈ U.powerset, Polynomial.C
        (((c:ℚ) + (BonsaiBoundedRoot.hull A U S).card + 1)⁻¹) *
          Polynomial.X^(U.card - S.card) := by
  classical
  rw [bonsai_omission_integral,bonsai_forest_omissions]
  simp only [finsetSum_coeff,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  let j := U.card - (hull A U S).card
  have l : j ≤ U.card := Nat.sub_le _ _
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · have e : ((c+U.card+1:ℕ):ℚ)-j = (c:ℚ) + (hull A U S).card + 1 := by
      have b : (hull A U S).card ≤ U.card := card_filter_le _ _
      rw [Nat.cast_succ,Nat.cast_add,show j = U.card - (hull A U S).card from rfl,Nat.cast_sub b]; ring
    rw [coeff_C_mul_X_pow,if_pos (show j = U.card-(U.filter fun x => ∃ y ∈ S, A x y).card from rfl),e,mul_comm]
  intro i _ ne
  rw [coeff_C_mul_X_pow,if_neg (show i ≠ U.card-(U.filter fun x => ∃ y ∈ S, A x y).card from ne),zero_mul]
