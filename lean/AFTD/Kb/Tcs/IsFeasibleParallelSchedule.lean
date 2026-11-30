import AFTD.Prelude

/-!
# is_feasible_parallel_schedule

Topic: approximation   Node: 775395b70c88

Provenance: formalization of a published result. Source: arXiv:2611.30731, Section 1, p. 3

A schedule on m identical parallel machines with machine assignment M : Fin n → Fin m and completion times C : Fin n → ℝ is feasible for processing times p : Fin n → ℝ if every job j starts at or after time 0 (so p j ≤ C j) and any two distinct jobs j ≠ k assigned to the same machine do not overlap in time (either C j ≤ C k - p k or C k ≤ C j - p j).
-/

/-- Feasibility of a non-preemptive schedule on m identical parallel machines. -/
def is_feasible_parallel_schedule (m : ℕ) {n : ℕ} (p : Fin n → ℝ) (M : Fin n → Fin m) (C : Fin n → ℝ) : Prop := (∀ j, p j ≤ C j) ∧
  (∀ j k, j ≠ k → M j = M k → C j ≤ C k - p k ∨ C k ≤ C j - p j)
