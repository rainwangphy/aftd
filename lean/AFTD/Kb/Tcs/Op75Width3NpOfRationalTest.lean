import AFTD.Prelude
import AFTD.Kb.Tcs.Op75Width3ShortZero
import AFTD.Kb.Tcs.PairEncodeInjective
import AFTD.Kb.Tcs.NondeterministicPolyTimeBounded
import AFTD.Kb.Tcs.ReluWidth3UnitIntervalZeroLanguage
import AFTD.Kb.Tcs.ReluEncodeNat
import AFTD.Kb.Tcs.PairEncode
import AFTD.Kb.Tcs.ReluNetworkHasUnitIntervalZero
import AFTD.Kb.Tcs.ReluNetwork3Encode
import AFTD.Kb.Tcs.EvalNetwork
import AFTD.Kb.Tcs.TimeBounded
import AFTD.Kb.Tcs.ReLUNetwork

/-!
# op75_width3_np_of_rational_test

Topic: np_completeness   Node: c88e3875da5d

Provenance: helper lemma. OP-75, arXiv:2610.06092, Remark 5.15. Helper for the width-three verification problem on the full unit interval.

If a polynomial-time machine recognizes exactly the paired words encoding a width-three network and a natural fraction in the unit interval with positive denominator at which the network vanishes, the width-three zero language belongs to verifier NP.
-/

theorem op75_width3_np_of_rational_test (p : Polynomial ℕ)
    (h : TimeBounded (Bool ⊕ Unit) (fun n => p.eval n)
      {z | ∃ (net : ReLUNetwork 3) (a b : ℕ),
        pairEncode (relu_network3_encode net) (relu_encode_nat a ++ relu_encode_nat b) = z ∧
        0 < b ∧ a ≤ b ∧ evalNetwork net ((a : ℝ) / (b : ℝ)) = 0}) :
    NondeterministicPolyTimeBounded Bool relu_width3_unit_interval_zero_language := by
  have boost (V : Language (Bool ⊕ Unit)) (hv : TimeBounded _ (fun n => p.eval n) V) :
      TimeBounded _ (fun n => (p + Polynomial.C 2 * Polynomial.X).eval n) V := by
    obtain ⟨f,⟨M,hM⟩,hf⟩ := hv
    refine ⟨f,⟨M,?_⟩,hf⟩
    intro n
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact (hM n).trans (Nat.le_add_right _ _)
  refine ⟨p + Polynomial.C 2 * Polynomial.X, _, boost _ h, ?_⟩
  · intro w
    constructor
    · rintro ⟨net,rfl,hz⟩
      obtain ⟨a,b,hb,hab,hlen,he⟩ := (op75_width3_short_zero net).mp hz
      refine ⟨relu_encode_nat a ++ relu_encode_nat b, ?_, net,a,b,rfl,hb,hab,he⟩
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact hlen.trans (Nat.le_add_left _ _)
    · rintro ⟨c,_,net,a,b,hpair,hb,hab,hz⟩
      have hb' : (0:ℝ) < b := by exact_mod_cast hb
      refine ⟨net,(pair_encode_injective hpair).1,_,⟨by positivity,?_⟩,hz⟩
      rw [div_le_iff₀ hb', one_mul]
      exact_mod_cast hab
