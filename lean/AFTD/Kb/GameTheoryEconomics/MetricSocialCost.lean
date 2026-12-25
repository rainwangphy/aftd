import AFTD.Prelude

/-!
# metric_social_cost

Topic: social_choice   Node: 43ae20f725c1

Provenance: formalization of a published result. Source: arXiv:2612.38211 Section 2

For natural numbers n and m, a metric space S, candidate locations y : Fin m → S, voter locations x : Fin n → S, and a candidate index c : Fin m, the social cost metric_social_cost y x c is defined as the sum over i : Fin n of the distances dist (y c) (x i) from candidate location y c to voter locations x i.
-/

/-- Social cost of candidate c with locations y and voter locations x in a metric space. -/
def metric_social_cost {S : Type*} [MetricSpace S] {n m : ℕ}
    (y : Fin m → S) (x : Fin n → S) (c : Fin m) : ℝ :=
  ∑ i : Fin n, dist (y c) (x i)
