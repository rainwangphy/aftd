import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergJoinBlocks
import AFTD.Kb.Tcs.AlternatingTverbergSixBlock5
import AFTD.Kb.Tcs.AlternatingTverbergSixBlock7
import AFTD.Kb.Tcs.AlternatingTverbergSixBlock8
import AFTD.Kb.Tcs.AlternatingTverbergSixBlock11
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialBlock
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_six_repeat

Topic: combinatorics   Node: 75f9c5d7bba2

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For any k ≥ 5 there is a six-color polynomial block of degree below k with length at least both k and 5(⌊6(k−1)/4⌋+1).
-/

set_option maxHeartbeats 1600000

/-- For any k ≥ 5 there is a six-color polynomial block of degree below k with length at least both k and 5(⌊6(k−1)/4⌋+1). -/
theorem alternating_tverberg_six_repeat (k : ℕ) (hk : 5 ≤ k) :
    ∃ n : ℕ, alternating_tverberg_polynomial_block 6 k n ∧
      k ≤ n ∧ (6*(k-1)/4+1)*5 ≤ n := by
  have u : alternating_tverberg_polynomial_block 6 1 5 := by
    refine ⟨fun i _ => if i.val=5 then -5 else 1,fun _ => 1,monotone_const,
      fun _ => one_pos,?_,?_⟩
    · intro j
      norm_num [Fin.sum_univ_succ]
    · intro j i h
      rw [Nat.mod_eq_of_lt (by omega : j.val<6)] at h
      have hi : i.val ≠ 5 := by omega
      simp [hi]
  have h5 := alternating_tverberg_six_block_5
  have h7 := alternating_tverberg_six_block_7
  have h8 := alternating_tverberg_six_block_8
  have h11 := alternating_tverberg_six_block_11
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k ≤ 12
    · interval_cases k
      · exact ⟨35,h5,by decide⟩
      · exact ⟨40,alternating_tverberg_join_blocks (by decide) (by decide) (by decide) h5 u,by decide⟩
      · exact ⟨53,h7,by decide⟩
      · exact ⟨60,h8,by decide⟩
      · exact ⟨65,alternating_tverberg_join_blocks (by decide) (by decide) (by decide) h8 u,by decide⟩
      · exact ⟨70,alternating_tverberg_join_blocks (by decide) (by decide) (by decide) h5 h5,by decide⟩
      · exact ⟨80,h11,by decide⟩
      · exact ⟨88,alternating_tverberg_join_blocks (by decide) (by decide) (by decide) h5 h7,by decide⟩
    obtain ⟨n,H,hn,hm⟩ := ih (k-8) (by omega) (by omega)
    have hb := alternating_tverberg_join_blocks (by decide) (by decide) (by decide) h8 H
    rw [show 8+(k-8)=k by omega] at hb
    exact ⟨60+n,hb,by omega⟩
