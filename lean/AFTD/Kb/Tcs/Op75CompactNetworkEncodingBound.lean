import AFTD.Prelude
import AFTD.Kb.Tcs.Op75CompactNetwork
import AFTD.Kb.Tcs.Op75CompactBlock
import AFTD.Kb.Tcs.Op75CompactFinal
import AFTD.Kb.Tcs.Op75CompactLayer
import AFTD.Kb.Tcs.ReluNetwork3Encode
import AFTD.Kb.Tcs.ReluEncodeHiddenLayer3
import AFTD.Kb.Tcs.ReluEncodeVec3
import AFTD.Kb.Tcs.ReluEncodeRat
import AFTD.Kb.Tcs.ReluEncodeInt
import AFTD.Kb.Tcs.ReluEncodeNat
import AFTD.Kb.Tcs.Op75CompactNetworkEncodingExact

/-!
# op75_compact_network_encoding_bound

Topic: np_completeness   Node: ee181fc7e910

Provenance: helper lemma. OP-75 seven-layer subset-sum construction; explicit bit-size bound for the target encoding.

The length of the binary encoding of the explicit network is at most 2000 times one plus the target encoding length and the sum, over weights, of one plus each weight encoding length.
-/

theorem op75_compact_network_encoding_bound (as : List ℕ) (t : ℕ) : (relu_network3_encode (op75_compact_network as t)).length ≤ 2000 * (1 + (as.map fun a => (relu_encode_nat a).length + 1).sum + (relu_encode_nat t).length) := by
  rw [op75_compact_network_encoding_exact]
  have he : (as.map fun a => (relu_encode_nat a).length + 1).sum =
      (as.map fun a => (relu_encode_nat a).length).sum + as.length := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      omega
  rw [he]
  omega
