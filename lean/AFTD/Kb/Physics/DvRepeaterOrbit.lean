import AFTD.Prelude
import AFTD.Kb.Physics.DvRepeaterMap

/-!
# dv_repeater_orbit

Topic: quantum_mechanics   Node: 2d18a5f2812d

Provenance: formalization of a published result. Source: OP-3628

For repeater width k, an infinite binary schedule w : ℕ → Bool, and initial concurrence c, dv_repeater_orbit k w c is the orbit sequence starting with c at step 0 and iteratively applying dv_repeater_map k (w n) at step n+1.
-/

/-- Orbit of an initial concurrence under an infinite schedule applying repeater maps iteratively. -/
noncomputable def dv_repeater_orbit (k : ℕ) (w : ℕ → Bool) (c : ℝ) : ℕ → ℝ := Nat.rec c (fun n x => dv_repeater_map k (w n) x)
