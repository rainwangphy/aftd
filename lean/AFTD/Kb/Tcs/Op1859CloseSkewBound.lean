import AFTD.Prelude
import AFTD.Kb.Tcs.HammingCloseSkewSystem
import AFTD.Kb.Tcs.Op1859CloseSkewREqOne
import AFTD.Kb.Tcs.Op1859CloseSkewREqTwo
import AFTD.Kb.Tcs.Op1859CloseSkewNEqRSucc
import AFTD.Kb.Tcs.HammingCloseSkewBoundOfGeneralSkewBound
import AFTD.Kb.Tcs.HammingSkewGeneralBound

/-!
# op_1859_close_skew_bound

Topic: combinatorics   Node: d81a178aa423

Provenance: formalization of a published result. Source: arXiv:2611.20820 Sec. 5.7, Conjecture 5.9

Let n > r >= 1 be natural numbers. If v and w are sequences of k points in {0,1}^n forming a close-skew system of radius r, then k <= 2^r.
-/

/-- Close-skew set-pair conjecture in Hamming space (OP-1859, Conjecture 5.9 of arXiv:2611.20820). -/
theorem op_1859_close_skew_bound {n r k : ℕ} (hn : r < n) (hr : 1 ≤ r)
    (v w : Fin k → Fin n → Bool) (h : hamming_close_skew_system r v w) :
    k ≤ 2 ^ r := by
  apply hamming_close_skew_bound_of_general_skew_bound v w h
  exact fun _ a b => hamming_skew_general_bound hn a b
