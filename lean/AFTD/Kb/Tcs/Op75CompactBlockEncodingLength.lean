import AFTD.Prelude
import AFTD.Kb.Tcs.Op75BlockEncodingTemplate
import AFTD.Kb.Tcs.Op75PositiveRatBitEncoding
import AFTD.Kb.Tcs.Op75NegativeRatBitEncoding
import AFTD.Kb.Tcs.ReluEncodeHiddenLayer3
import AFTD.Kb.Tcs.Op75BlockTemplateSuffix
import AFTD.Kb.Tcs.ReLUHiddenLayer
import AFTD.Kb.Tcs.Op75BlockTemplateMiddle
import AFTD.Kb.Tcs.ReluEncodeRat
import AFTD.Kb.Tcs.Op75BlockTemplatePrefix
import AFTD.Kb.Tcs.ReluEncodeNat
import AFTD.Kb.Tcs.Op75CompactBlock

/-!
# op75_compact_block_encoding_length

Topic: np_completeness   Node: 83613c28767f

Provenance: helper lemma. Encoding-length accounting toward OP-75, arXiv:2610.06092.

One compiled seven-layer block has 511 fixed bits plus twice the source integer encoding length.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem op75_compact_block_encoding_length (a : ℕ) :
    ((op75_compact_block a).flatMap (fun l => true :: relu_encode_hidden_layer3 l)).length =
      511 + 2 * (relu_encode_nat a).length := by
  rw [op75_block_encoding_template, op75_positive_rat_bit_encoding, op75_negative_rat_bit_encoding]
  simp only [List.length_append, List.length_cons]
  have h_prefix : op75_block_template_prefix.length = 103 := rfl
  have h_middle : op75_block_template_middle.length = 70 := rfl
  have h_suffix : op75_block_template_suffix.length = 330 := rfl
  have h_nat1 : (relu_encode_nat 1).length = 3 := rfl
  omega
