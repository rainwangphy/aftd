import AFTD.Prelude
import AFTD.Kb.Tcs.Op75Width3IntegerVerifier
import AFTD.Kb.Tcs.ReLUNetwork
import AFTD.Kb.Tcs.ReluEncodeNat
import AFTD.Kb.Tcs.ReluNetwork3Encode
import AFTD.Kb.Tcs.EvalNetwork
import AFTD.Kb.Tcs.PairEncode

/-!
# op75_width3_integer_verifier_spec

Topic: np_completeness   Node: b0e26177efbb

Provenance: helper lemma. OP-75, arXiv:2610.06092, Corollary 5.12 and Remark 5.15. Explicit binary certificate verification for the width-three NP membership direction.

The integer verifier accepts exactly the paired words encoding a width-three network and a fraction a/b of natural numbers with positive denominator, a at most b, and real output zero.
-/

theorem op75_width3_integer_verifier_spec (z : List (Bool ⊕ Unit)) :
    op75_width3_integer_verifier z = true ↔
      ∃ (net : ReLUNetwork 3) (a b : ℕ),
        pairEncode (relu_network3_encode net) (relu_encode_nat a ++ relu_encode_nat b) = z ∧
        0 < b ∧ a ≤ b ∧ evalNetwork net ((a : ℝ) / (b : ℝ)) = 0 := by
  unfold op75_width3_integer_verifier
  constructor
  · intro h
    dsimp only at h
    split at h
    next hpair =>
      obtain ⟨N,a,b,hw,hc,hval⟩ := (Op75Check.test_spec _ _).1 h
      exact ⟨N,a,b,by rw [hw,hc,hpair],hval⟩
    next => contradiction
  · rintro ⟨N,a,b,rfl,hval⟩
    rw [Op75Check.words_pair]
    simp only [↓reduceIte]
    exact (Op75Check.test_spec _ _).2 ⟨N,a,b,rfl,rfl,hval⟩
