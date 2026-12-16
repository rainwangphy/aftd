import AFTD.Prelude
import AFTD.Kb.Tcs.QBurningNumber

/-!
# burning_number

Topic: graphs   Node: 0fe5bf235e9a

Provenance: formalization of a published result. Source: Bonato, Janssen, and Roshanbin (2016), arXiv:1509.05376; arXiv:2612.17645, Lemma 2.3

For a simple graph G on vertex type V, burning_number G is defined as the q-burning number q_burning_number G ⟨1, Nat.one_pos⟩ with parameter 1.
-/

/-- The burning number of a simple graph G, defined as the q-burning number with parameter 1. -/
noncomputable def burning_number {V : Type*} (G : SimpleGraph V) : ℕ := q_burning_number G ⟨1, Nat.one_pos⟩
