import AFTD.Prelude
import AFTD.Kb.Tcs.Op75Width3NpOfRationalTest
import AFTD.Kb.Tcs.Op75SubsetReductionHard
import AFTD.Kb.Tcs.Op75SubsetLanguageKarpReduction
import AFTD.Kb.Tcs.ReluWidth3UnitIntervalZeroLanguage
import AFTD.Kb.Tcs.PairEncode
import AFTD.Kb.Tcs.TimeBounded
import AFTD.Kb.Tcs.NPHard
import AFTD.Kb.Tcs.Op75SubsetLanguage
import AFTD.Kb.Tcs.ReluNetwork3Encode
import AFTD.Kb.Tcs.ReLUNetwork
import AFTD.Kb.Tcs.EvalNetwork
import AFTD.Kb.Tcs.ReluEncodeNat
import AFTD.Kb.Tcs.NondeterministicPolyTimeBounded

/-!
# op75_width3_np_complete_of_subset_and_test

Topic: np_completeness   Node: e377d3e8b62d

Provenance: helper lemma. OP-75, arXiv:2610.06092, Remark 5.15. Helper for the width-three verification problem on the full unit interval.

Assuming hardness of the canonical binary subset-sum language for NP and a polynomial-time recognizer of exactly the paired network and rational zero encodings with positive denominator in the unit interval, the width-three zero language is NP-complete.
-/

theorem op75_width3_np_complete_of_subset_and_test (hs : NPHard op75_subset_language)
    (p : Polynomial ℕ)
    (h : TimeBounded (Bool ⊕ Unit) (fun n => p.eval n)
      {z | ∃ (net : ReLUNetwork 3) (a b : ℕ),
        pairEncode (relu_network3_encode net) (relu_encode_nat a ++ relu_encode_nat b) = z ∧
        0 < b ∧ a ≤ b ∧ evalNetwork net ((a : ℝ) / (b : ℝ)) = 0}) :
    NondeterministicPolyTimeBounded Bool relu_width3_unit_interval_zero_language ∧
      NPHard relu_width3_unit_interval_zero_language := by
  exact ⟨op75_width3_np_of_rational_test p h, op75_subset_reduction_hard hs op75_subset_language_karp_reduction⟩
