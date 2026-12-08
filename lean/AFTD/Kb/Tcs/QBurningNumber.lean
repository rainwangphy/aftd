import AFTD.Prelude

/-!
# q_burning_number

Topic: graphs   Node: ad116114c08b

Provenance: formalization of a published result. Source: arXiv:2612.02839 Section 2

For a simple graph G on vertex type V and a positive integer parameter q : ℕ+, the q-burning number q_burning_number G q is the infimum in ℕ of all t : ℕ such that there exists a sequence of sources x : Fin t → Fin q → V covering every vertex v : V, in the sense that there exist s : Fin t and j : Fin q with G.edist (x s j) v ≤ (t - 1 - s.val : ℕ∞).
-/

/-- The q-burning number of a simple graph with parameter q. -/
noncomputable def q_burning_number {V : Type*} (G : SimpleGraph V) (q : ℕ+) : ℕ := sInf { t : ℕ | ∃ x : Fin t → Fin q → V, ∀ v : V, ∃ (s : Fin t) (j : Fin q), G.edist (x s j) v ≤ (t - 1 - s.val : ℕ∞) }
