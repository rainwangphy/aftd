import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapCutRound

/-!
# kneser_overlap_cut_marginal

Topic: combinatorics   Node: 4341121aa184

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

Multiplying the fee at enlarged rank j by binomial(N,j) gives the old total fee at ranks j without and j−1 with the bit in expectation. Out-of-range ranks contribute zero.
-/

open Finset in
theorem kneser_overlap_cut_marginal {N j u b v d : ℕ}
    (hn : 0 < N) (hu : b ≤ u) (hu' : u ≤ b+1) (hv : d ≤ v) (hv' : v ≤ d+1)
    (rev : ℕ → Bool) :
    let idx (l t : ℕ) := if rev l then N-1-t else t
    let step (l r t : ℕ) := if l = r ∧ idx l t < l then l+1 else l
    let fee (n r x y : ℕ) := (if r < x then 1 else 0) + (if r+y < n then 1 else 0)
    (∑ t ∈ range N, N.choose j * fee (N+1) j (step u b t) (step v d t)) =
      N * ((N-1).choose j * fee N j u d +
        if 0 < j then (N-1).choose (j-1) * fee N (j-1) b v else 0) := by
  intro idx step fee
  by_cases w : j ≤ N
  · have L : N * (N-1).choose j = (N-j)*N.choose j := by
      have eq := Nat.choose_mul_succ_eq (N-1) j
      rw [Nat.sub_add_cancel hn] at eq
      rw [Nat.mul_comm N,eq,Nat.mul_comm]
    have h := (kneser_overlap_cut_round w hu hu' hv hv' rev).1
    rw [← mul_sum]
    unfold fee
    simp only [Nat.lt_succ_iff]
    rw [h,mul_add N,← mul_assoc N,L]
    by_cases j0 : 0 < j
    · have R : N * (N-1).choose (j-1) = j*N.choose j := by
        have e := Nat.add_one_mul_choose_eq (N-1) (j-1)
        rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel j0, Nat.mul_comm _ j] at e
        exact e
      rw [if_pos j0,← mul_assoc N,R]
      simp only [show (j-1<b) ↔ (j≤b) by omega, show (j-1+v<N) ↔ (j+v≤N) by omega]
      ring
    · rw [if_neg j0,show j=0 by omega]
      ring
  · have e := Nat.choose_eq_zero_of_lt (show N < j by omega)
    have f := Nat.choose_eq_zero_of_lt (show N-1 < j by omega)
    have g := Nat.choose_eq_zero_of_lt (show N-1 < j-1 by omega)
    simp [e,f,g]
