import AFTD.Prelude
import AFTD.Kb.Tcs.BrgcWord
import AFTD.Kb.Tcs.BrgcNecklaceFirstRank
import AFTD.Kb.Tcs.BitwordNecklaceAdjacent
import AFTD.Kb.Tcs.BitwordNecklaceAdjacentOfBrgcRankReflection
import AFTD.Kb.Tcs.BrgcConsecutiveFirstRankWordOneBit
import AFTD.Kb.Tcs.BrgcNecklaceFirstRankModFour
import AFTD.Kb.Tcs.BitwordRotate

/-!
# brgc_necklace_order_consecutive_adjacent_of_prime

Topic: combinatorics   Node: 1d1a7512eb6e

Provenance: formalization of a published result. Source: Conjecture 1 of arXiv:2610.24758 (prime case of a conjecture of Degni and Drisko, 2007). Proved earlier at every length, in Lean, at https://github.com/emzeay/degni-drisko-conjecture (2026-12-05); the proof here is a different argument for prime lengths.

For every prime n, consecutive necklaces of D_n (the nonconstant binary necklaces of length n ordered by the binary reflected Gray code rank of their first occurrence) are adjacent in the necklace graph Q_n: some representatives differ in exactly one bit.
-/

theorem brgc_necklace_order_consecutive_adjacent_of_prime :
    ∀ n : ℕ, n.Prime → ∀ t t' : ℕ, brgc_necklace_first_rank n t →
      brgc_necklace_first_rank n t' → t < t' →
      (∀ s, t < s → s < t' → ¬ brgc_necklace_first_rank n s) →
      bitword_necklace_adjacent n (brgc_word t) (brgc_word t') := by
  intro n hp t u ht hu tu between
  obtain ⟨k,hk,e⟩ := brgc_consecutive_first_rank_word_one_bit n hp t u ht hu tu between
  exact ⟨0,hp.pos,k,hk,by simpa only [Function.iterate_zero_apply] using e⟩
