import AFTD.Prelude
import AFTD.Kb.Physics.DvDiamondFixedPoint
import AFTD.Kb.Physics.DvRepeaterOrbit

/-!
# dv_repeater_threshold

Topic: quantum_mechanics   Node: eedd6eb80e5d

Provenance: formalization of a published result. Source: OP-3628

For repeater width k : ℕ and schedule w : ℕ → Bool, dv_repeater_threshold k w is the real number c chosen by Classical.epsilon such that for all n : ℕ, the orbit dv_repeater_orbit k w c n remains in the closed interval Set.Icc (r^2) r, where r = dv_diamond_fixed_point k.
-/

/-- Critical concurrence threshold whose orbit under schedule w stays in [r^2, r]. -/
noncomputable def dv_repeater_threshold (k : ℕ) (w : ℕ → Bool) : ℝ :=
  let r := dv_diamond_fixed_point k
  Classical.epsilon (fun c => ∀ n : ℕ, dv_repeater_orbit k w c n ∈ Set.Icc (r^2) r)
