import AFTD.Prelude
import AFTD.Kb.Tcs.Op1058SplitEdistLeTwo
import AFTD.Kb.Tcs.Op1058Split

/-!
# op1058_split_connected

Topic: graphs   Node: c839db83e5e6

Provenance: helper lemma. Proof of the counterexample to OP-1058, arXiv:2611.03956 Question 1.1.

The ordered-pair split graph is connected.
-/

theorem op1058_split_connected : op1058_split.Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨fun a b => SimpleGraph.reachable_of_edist_ne_top ?_, inferInstance⟩
  exact ne_top_of_le_ne_top (by norm_num) (op1058_split_edist_le_two a b)
