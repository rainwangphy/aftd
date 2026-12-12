import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedBurningInstanceCode
import AFTD.Kb.Tcs.ReluEncodeNat

/-!
# weighted_burning_instance_code_length

Topic: approximation   Node: 693b48bf7a58

Provenance: helper lemma. Sanity lemma for the encoding used in the statement of OP-2881.

The instance code of (n, G, w) has length n + 1 + n*n plus the sum over the vertices i of the length of relu_encode_nat (w i): polynomial in n and the bit lengths of the weights.
-/

theorem weighted_burning_instance_code_length (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ+) :
    (weighted_burning_instance_code n G w).length =
      n + 1 + n * n + ((List.finRange n).map (fun i => (relu_encode_nat ((w i : ℕ+) : ℕ)).length)).sum := by
  simp [weighted_burning_instance_code, List.length_flatMap]
  omega
