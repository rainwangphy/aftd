import AFTD.Prelude
import AFTD.Kb.Tcs.Op1058SunEdistLeTwo
import AFTD.Kb.Tcs.Op1058Sun

/-!
# op1058_sun_connected

Topic: graphs   Node: c14db6ec32f6

Provenance: helper lemma. Proof of the counterexample to OP-1058, arXiv:2611.03956 Question 1.1.

The three-sun is connected.
-/

theorem op1058_sun_connected : op1058_sun.Connected := by
  refine ⟨fun a b => SimpleGraph.reachable_of_edist_ne_top ?_⟩
  exact ne_top_of_le_ne_top (by norm_num) (op1058_sun_edist_le_two a b)
