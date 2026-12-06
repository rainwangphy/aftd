import AFTD.Prelude
import AFTD.Kb.Tcs.OnlineStoppingValue

/-!
# onlineStoppingValue_const_zero

Topic: online_algorithms   Node: 811c068aac08

Provenance: helper lemma. arXiv:2612.01408 Section 2

The realized reward of the rule that always stops at step 0 on sequence v is v 0.
-/

/-- The rule stopping at step 0 obtains payoff v 0. -/
lemma onlineStoppingValue_const_zero (n : ℕ) [NeZero n] (v : Fin n → ℝ) :
    onlineStoppingValue (fun _ => (some 0 : Option (Fin n))) v = v 0 := rfl
