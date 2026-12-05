import AFTD.Prelude

/-!
# RootedMomentArm.forward

Topic: graphs   Node: 0af1d18906a9

Provenance: helper lemma. step towards one_extra_bounded_joint_moment_orbit_obstruction

The directed 'forward' relation of the moment-arm graph: arm steps x -> x+1 for x <= d, plus the two leaf edges 0 -> d+2 and 0 -> d+3.
-/

def RootedMomentArm.forward (d : ℕ) (x y : Fin (d+4)) : Prop := (x.val ≤ d ∧ y.val = x.val+1) ∨ (x.val = 0 ∧ (y.val = d+2 ∨ y.val = d+3))
