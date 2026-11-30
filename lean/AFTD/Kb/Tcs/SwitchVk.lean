import AFTD.Prelude
import AFTD.Kb.Tcs.SwitchQk

/-!
# switch_vk

Topic: learning   Node: 0e012431a7f7

Provenance: formalization of a published result. Source: arXiv:2611.28727 Fig. 9

For natural numbers k and x, switch_vk k x is defined as Nat.findGreatest (fun d => switch_qk k d ≤ x) x, the greatest natural number d ≤ x such that switch_qk k d ≤ x.
-/

/-- The threshold inverse v_k(x) = max {d : Q_k(d) ≤ x}. -/
def switch_vk (k x : ℕ) : ℕ := Nat.findGreatest (fun d => switch_qk k d ≤ x) x
