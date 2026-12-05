import AFTD.Prelude
import AFTD.Kb.Tcs.ExchangeableCountInclusion

/-!
# weighted_powerset_inclusion_by_count

Topic: online_algorithms   Node: 7748d1cc2c5c

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

An exchangeable subset weight summed over supersets of a fixed set is its binomial count transform.
-/

open Finset

theorem weighted_powerset_inclusion_by_count {V : Type*} [DecidableEq V]
    (T J : Finset V) (hJ : J⊆T) (w : ℕ → ℝ) :
    (∑ S∈T.powerset,if J⊆S then w S.card else 0)=exchangeable_count_inclusion T.card J.card w := by
  classical
  rw [sum_powerset]
  apply sum_congr rfl
  intro k _
  by_cases h : J.card≤ k
  · rw [if_pos h,← sum_filter]
    have hc := card_filter_powersetCard_subset J T k hJ h
    calc
      _ = ∑ _S∈(T.powersetCard k).filter (fun S => J⊆S),w k := by
        apply sum_congr rfl
        intro S hS
        rw [(mem_powersetCard.mp (mem_filter.mp hS).1).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul,hc]
  · rw [if_neg h]
    apply sum_eq_zero
    intro S hS
    exact if_neg (fun hsub => h ((card_le_card hsub).trans_eq (mem_powersetCard.mp hS).2))
