import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergPolynomialBlock
import AFTD.Kb.Tcs.AlternatingTverbergJoinBlocks
import AFTD.Kb.Tcs.AlternatingTverbergFiveBase
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_five_repeat

Topic: combinatorics   Node: 9ec5d1d95cf3

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For a,b ≥ 0 there is a polynomial block on five colors of length 29a+4b with degree below 5a+b.
-/

set_option maxHeartbeats 1600000

/-- For a,b ≥ 0 there is a polynomial block on five colors of length 29a+4b with degree below 5a+b. -/
theorem alternating_tverberg_five_repeat (a b : ℕ) :
    alternating_tverberg_polynomial_block 5 (5*a+b) (29*a+4*b) := by
  have unit : alternating_tverberg_polynomial_block 5 1 4 := by
    refine ⟨fun i _ => if i.val=4 then -4 else 1,fun _ => 1,monotone_const,
      fun _ => one_pos,?_,?_⟩
    · intro j
      norm_num [Fin.sum_univ_succ]
    · intro j i h
      rw [Nat.mod_eq_of_lt (by omega : j.val<5)] at h
      have hi : i.val ≠ 4 := by omega
      simp [hi]
  induction a with
  | zero =>
    simp only [Nat.mul_zero,zero_add]
    induction b with
    | zero =>
      exact ⟨fun _ _ => 0,fun _ => 1,monotone_const,fun _ => one_pos,fun a => Fin.elim0 a,
        fun j => Fin.elim0 j⟩
    | succ b ih =>
      rw [Nat.mul_succ, Nat.add_comm (4*b),Nat.add_comm b 1]
      exact alternating_tverberg_join_blocks (by decide) (by decide) (by decide) unit ih
  | succ a ih =>
    rw [Nat.mul_succ,Nat.mul_succ, Nat.add_comm (5*a),Nat.add_comm (29*a),Nat.add_assoc,Nat.add_assoc]
    exact alternating_tverberg_join_blocks (by decide) (by decide) (by decide)
      alternating_tverberg_five_base ih
