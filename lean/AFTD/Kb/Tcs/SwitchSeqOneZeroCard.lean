import AFTD.Prelude
import AFTD.Kb.Tcs.SwitchSeq

/-!
# switch_seq_one_zero_card

Topic: learning   Node: eeea5b585ea3

Provenance: helper lemma. arXiv:2611.28727 Fig. 9

The concept class switch_seq 1 0 of binary sequences of length 1 with at most 0 switches has cardinality 2.
-/

/-- The concept class of 0-switch binary sequences on 1 element has cardinality 2. -/
theorem switch_seq_one_zero_card : (switch_seq 1 0).card = 2 := rfl
