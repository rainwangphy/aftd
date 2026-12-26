import AFTD.Prelude
import AFTD.Kb.Tcs.Op75Width3IntegerVerifierSpec
import AFTD.Kb.Tcs.Op75Width3NpOfRationalTest
import AFTD.Kb.Tcs.NondeterministicPolyTimeBounded
import AFTD.Kb.Tcs.ReluNetwork3Encode
import AFTD.Kb.Tcs.ReluWidth3UnitIntervalZeroLanguage
import AFTD.Kb.Tcs.EvalNetwork
import AFTD.Kb.Tcs.ReLUNetwork
import AFTD.Kb.Tcs.PairEncode
import AFTD.Kb.Tcs.Op75Width3IntegerVerifier
import AFTD.Kb.Tcs.ReluEncodeNat

/-!
# op75_width3_np_of_integer_machine

Topic: np_completeness   Node: 90c1055d262f

Provenance: helper lemma. OP-75, arXiv:2610.06092, Corollary 5.12 and Remark 5.15. Explicit binary certificate verification for the width-three NP membership direction.

If a polynomial-time finite stack machine computes the given Boolean verifier from paired words with the identity input encoding and the single-bit output encoding, then the width-three zero language belongs to NP.
-/

theorem op75_width3_np_of_integer_machine
    (h : Nonempty (Turing.TM2ComputableInPolyTime
      (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit)) Computability.encodeBool
      op75_width3_integer_verifier)) :
    NondeterministicPolyTimeBounded Bool relu_width3_unit_interval_zero_language := by
  obtain ⟨M⟩ := h
  apply op75_width3_np_of_rational_test M.time
  refine ⟨op75_width3_integer_verifier, ⟨M.toTM2ComputableInTime, fun _ => le_rfl⟩, ?_⟩
  exact fun z => (op75_width3_integer_verifier_spec z).symm
