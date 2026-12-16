import AFTD.Prelude
import AFTD.Kb.Physics.DvDiamondUniqueSchedules

/-!
# dv_diamond_prefix_count

Topic: quantum_mechanics   Node: 70818674b795

Provenance: formalization of a published result. Source: OP-3628

For width k : ℕ and length n : ℕ, dv_diamond_prefix_count k n is the Nat.card of the image of dv_diamond_unique_schedules k under the prefix map sending w : ℕ → Bool to its restriction fun i : Fin n => w i.
-/

/-- Number of distinct length-n prefixes of schedules in U_k. -/
noncomputable def dv_diamond_prefix_count (k : ℕ) (n : ℕ) : ℕ := Nat.card ((fun (w : ℕ → Bool) (i : Fin n) => w i) '' dv_diamond_unique_schedules k)
