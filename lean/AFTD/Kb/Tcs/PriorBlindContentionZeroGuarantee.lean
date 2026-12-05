import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindContentionGuarantee

/-!
# prior_blind_contention_zero_guarantee

Topic: online_algorithms   Node: 0c0ed418be06

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

Always selecting the empty set guarantees zero for every capacity and independence order.
-/

open Finset Filter

theorem prior_blind_contention_zero_guarantee (t k : ℕ) : prior_blind_contention_guarantee t k 0 := by
  classical
  intro n _ x _ _
  refine ⟨fun _ S => if S=∅ then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro R S; dsimp only; split_ifs <;> norm_num
  · intro R; simp
  · intro R S h
    apply if_neg
    intro he; subst S; exact h ⟨empty_subset _,by simp⟩
  · intro μ hμ _ _ i _
    rw [zero_mul]
    exact sum_nonneg (fun R _ => mul_nonneg (hμ R) (sum_nonneg (fun S _ => by dsimp only; split_ifs <;> norm_num)))
