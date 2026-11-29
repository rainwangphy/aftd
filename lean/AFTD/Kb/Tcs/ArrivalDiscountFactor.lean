import AFTD.Prelude

/-!
# arrival_discount_factor

Topic: algorithms   Node: 523d7cac2abd

Provenance: formalization of a published result. Source: arXiv:2611.33785, eq. (2.3)

For a finite type V and period lengths d : V → ℕ, arrival_discount_factor d is the real discount factor 1 - 1 / (4 * (|V| * ∏ v : V, d v)^2).
-/

/-- Discount factor q = 1 - 1 / (4 * M^2) for a periodic routing network with internal vertices V and periods d. -/
noncomputable def arrival_discount_factor {V : Type*} [Fintype V] (d : V → ℕ) : ℝ := 1 - 1 / (4 * ((Fintype.card V * ∏ v : V, d v : ℝ) ^ 2))
