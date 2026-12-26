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
import AFTD.Kb.Tcs.Op75BlockEncodingTemplate
import AFTD.Kb.Tcs.Op75FinalEncodingTemplate
import AFTD.Kb.Tcs.Op75PositiveRatBitEncoding
import AFTD.Kb.Tcs.Op75NegativeRatBitEncoding
import AFTD.Kb.Tcs.ReLUHiddenLayer
import AFTD.Kb.Tcs.Op75BlockTemplateSuffix
import AFTD.Kb.Tcs.ReLUNetwork
import AFTD.Kb.Tcs.Op75BlockTemplatePrefix
import AFTD.Kb.Tcs.Op75FinalTemplatePrefix
import AFTD.Kb.Tcs.Op75BlockTemplateMiddle

/-!
# op75_compact_network_encoding_exact

Topic: np_completeness   Node: e00fec9ee352

Provenance: helper lemma. OP-75 seven-layer subset-sum construction; exact size of the specified binary network encoding.

The binary encoding of the explicit network has length 124 plus 511 times the number of weights plus twice the sum of the natural-number encoding lengths of the weights and target.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem in1196_block_encoding_length (a : ℕ) :
    ((op75_compact_block a).flatMap (fun l => true :: relu_encode_hidden_layer3 l)).length =
      511 + 2 * (relu_encode_nat a).length := by
  rw [op75_block_encoding_template, op75_positive_rat_bit_encoding,
    op75_negative_rat_bit_encoding]
  simp only [List.length_append, List.length_cons]
  have h : op75_block_template_prefix.length + op75_block_template_middle.length +
      op75_block_template_suffix.length = 503 := by decide
  have h1 : (relu_encode_nat 1).length = 3 := by decide
  omega

theorem in1196_final_encoding_length (t : ℕ) :
    (true :: relu_encode_hidden_layer3 (op75_compact_final t)).length =
      65 + 2 * (relu_encode_nat t).length := by
  rw [op75_final_encoding_template, op75_negative_rat_bit_encoding,
    op75_positive_rat_bit_encoding]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
  have h : op75_final_template_prefix.length = 57 := by decide
  have h1 : (relu_encode_nat 1).length = 3 := by decide
  omega

theorem in1196_blocklist_encoding_length (as : List ℕ) :
    ((as.flatMap op75_compact_block).flatMap (fun l => true :: relu_encode_hidden_layer3 l)).length =
      511 * as.length + 2 * (as.map fun a => (relu_encode_nat a).length).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.length_append, List.length_cons,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [in1196_block_encoding_length, ih]
    omega

theorem op75_compact_network_encoding_exact (as : List ℕ) (t : ℕ) : (relu_network3_encode (op75_compact_network as t)).length = 124 + 511 * as.length + 2 * ((as.map fun a => (relu_encode_nat a).length).sum + (relu_encode_nat t).length) := by
  have hframe : (relu_encode_vec3 ![1,0,0]).length + (relu_encode_vec3 ![0,0,0]).length +
      (relu_encode_vec3 ![1,1,1]).length + (relu_encode_rat (0 : ℚ)).length + 1 = 59 := by decide
  simp only [relu_network3_encode, op75_compact_network, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons, List.length_nil,
    Nat.add_zero]
  have hfinal := in1196_final_encoding_length t
  simp only [List.length_cons] at hfinal
  rw [in1196_blocklist_encoding_length]
  omega
