import AFTD.Prelude

/-!
# gen_kserver_dist

Topic: online_algorithms   Node: 29d31c9375f3

Provenance: formalization of a published result. Source: arXiv:2612.40044 Definition 2.1

In generalized k-server with server i moving in metric space M i, the movement cost between configurations x and y is the sum of distances sum_{i=1}^k dist (x i) (y i).
-/

/-- Distance between two configurations in generalized k-server as the sum of coordinate distances. -/
def gen_kserver_dist {k : ℕ} {M : Fin k → Type*} [∀ i, Dist (M i)]
    (x y : ∀ i, M i) : ℝ :=
  ∑ i : Fin k, dist (x i) (y i)
