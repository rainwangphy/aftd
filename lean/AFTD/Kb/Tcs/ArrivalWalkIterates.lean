import AFTD.Prelude

/-!
# arrival_walk_iterates

Topic: algorithms   Node: 5633fe17e1f4

Provenance: formalization of a published result. Source: arXiv:2611.33785, Section 2.2

For a type V with decidable equality, an origin vertex o : V, an inflow map H : (V → ℝ) → (V → ℝ), and a step count k : ℕ, arrival_walk_iterates o H k is the vector in V → ℝ defined recursively by 0 at step 0 and Pi.single o 1 + H (arrival_walk_iterates o H k) at step k + 1.
-/

/-- Walk iterates U^(k) counting departures in the first min(k, T) moves. -/
def arrival_walk_iterates {V : Type*} [DecidableEq V]
    (o : V) (H : (V → ℝ) → (V → ℝ)) : ℕ → (V → ℝ)
| 0 => 0
| k + 1 => Pi.single o 1 + H (arrival_walk_iterates o H k)
