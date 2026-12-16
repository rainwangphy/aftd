import AFTD.Prelude
import AFTD.Kb.Physics.DvRepeaterThreshold

/-!
# dv_diamond_unique_schedules

Topic: quantum_mechanics   Node: 233491075702

Provenance: formalization of a published result. Source: OP-3628

For repeater width k : ℕ, dv_diamond_unique_schedules k is the set of infinite binary schedules w : ℕ → Bool such that for all schedules w' : ℕ → Bool, dv_repeater_threshold k w' = dv_repeater_threshold k w implies w' = w.
-/

/-- The set U_k of schedules whose critical threshold is unique across the entire binary schedule space. -/
def dv_diamond_unique_schedules (k : ℕ) : Set (ℕ → Bool) := { w : ℕ → Bool | ∀ w' : ℕ → Bool, dv_repeater_threshold k w' = dv_repeater_threshold k w → w' = w }
