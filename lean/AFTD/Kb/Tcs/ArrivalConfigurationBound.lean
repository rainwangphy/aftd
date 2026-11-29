import AFTD.Prelude

/-!
# arrival_configuration_bound

Topic: algorithms   Node: e0b586492914

Provenance: formalization of a published result. Source: arXiv:2611.33785, eq. (2.3)

For a finite type V and period lengths d : V → ℕ, arrival_configuration_bound d is the product of the number of vertices in V and the product of the period lengths d v over all v in V.
-/

/-- Configuration bound M = |V| * ∏ d_v on pre-departure configurations in a periodic routing network. -/
def arrival_configuration_bound {V : Type*} [Fintype V] (d : V → ℕ) : ℕ := Fintype.card V * ∏ v : V, d v
