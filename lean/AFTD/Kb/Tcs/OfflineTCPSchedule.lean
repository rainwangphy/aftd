import AFTD.Prelude

/-!
# OfflineTCPSchedule

Topic: algorithms   Node: 2bf039caaeeb

Provenance: formalization of a published result. Source: scout/2611-33678-online-network-design-with-batch-processing.md:490

A schedule for n jobs is parameterized by n : ℕ and consists of a natural number m (the number of batches), a surjective assignment function batch : Fin n → Fin m, and a launch time function launch : Fin m → ℚ.
-/

/-- A schedule for n jobs partitioned into m batches with launch times. -/
structure OfflineTCPSchedule (n : ℕ) where
  m : ℕ
  batch : Fin n → Fin m
  launch : Fin m → ℚ
  batch_surj : Function.Surjective batch
