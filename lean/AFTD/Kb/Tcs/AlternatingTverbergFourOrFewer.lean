import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergSimplexSite
import AFTD.Kb.Tcs.AlternatingTverbergDenseSite
import AFTD.Kb.Tcs.AlternatingTverbergInsertionIff
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness

/-!
# alternating_tverberg_four_or_fewer

Topic: combinatorics   Node: 8207d527737a

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Compare the upper bound (1) in the paper.

For every dimension d ≥ 1, every number of colors 2 ≤ r ≤ 4 and every tolerance t ≥ 0, the alternating threshold equals its value at zero tolerance plus rt.
-/

set_option maxHeartbeats 1600000

/-- For every dimension d ≥ 1, every number of colors 2 ≤ r ≤ 4 and every tolerance t ≥ 0, the alternating threshold equals its value at zero tolerance plus rt. -/
theorem alternating_tverberg_four_or_fewer {d r : ℕ} (hd : 1 ≤ d)
    (hr : 2 ≤ r) (hr' : r ≤ 4) (t : ℕ) :
    alternating_tverberg_number d r t = alternating_tverberg_number d r 0 + r*t := by
  suffices h : alternating_tverberg_insertion_witness d r (alternating_tverberg_number d r 0 - 1)
    from (alternating_tverberg_insertion_iff hd hr).mpr h t
  by_cases h : alternating_tverberg_number d r 0 - 1 ≤ (d+1)*(r-1)
  · exact alternating_tverberg_simplex_site hr h
  have hdn := Nat.le_mul_of_pos_right (d+1) (show 0 < r-1 by omega)
  refine alternating_tverberg_dense_site (m := d+1) hr (by omega) (by omega)
    (by have := Nat.mul_le_mul_right (d+1) hr'; rw [show d+2 = d+1+1 by omega, Nat.mul_succ]; omega) ?_
  intro ht
  have : alternating_tverberg_number d r 0 ≤ alternating_tverberg_number d r 0 - 1 :=
    Nat.sInf_le (s := {n | alternating_tverberg_tolerant d r 0 n}) ht
  omega
