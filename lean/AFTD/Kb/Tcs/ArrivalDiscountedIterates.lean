import AFTD.Prelude

/-!
# arrival_discounted_iterates

Topic: algorithms   Node: 4443b24146fc

Provenance: formalization of a published result. Source: arXiv:2611.33785, Section 2.2

For a type V with decidable equality, an origin vertex o : V, a real discount factor q : ℝ, an inflow map H : (V → ℝ) → (V → ℝ), and a step count k : ℕ, arrival_discounted_iterates o q H k is the vector in V → ℝ defined recursively by 0 at step 0 and Pi.single o 1 + q • H (arrival_discounted_iterates o q H k) at step k + 1.
-/

/-- Discounted iterates X^(k) starting from 0. -/
def arrival_discounted_iterates {V : Type*} [DecidableEq V]
    (o : V) (q : ℝ) (H : (V → ℝ) → (V → ℝ)) : ℕ → (V → ℝ)
| 0 => 0
| k + 1 => Pi.single o 1 + q • H (arrival_discounted_iterates o q H k)
