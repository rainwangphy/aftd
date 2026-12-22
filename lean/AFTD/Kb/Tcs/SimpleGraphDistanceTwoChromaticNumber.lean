import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsDistanceTwoColoring

/-!
# simple_graph_distance_two_chromatic_number

Topic: graphs   Node: 58e42a11a9e6

Provenance: formalization of a published result. Source: arXiv:2612.31272 Sec. 1

The 2-distance chromatic number of a simple graph G on vertex type V is the extended natural number in ℕ∞ defined as the infimum over all n : ℕ such that there exists a 2-distance coloring c : V → Fin n of G, evaluating to ⊤ if no finite coloring exists.
-/

/-- The 2-distance chromatic number is the infimum in ℕ∞ over color counts of 2-distance colorings. -/
noncomputable def simple_graph_distance_two_chromatic_number {V : Type*} (G : SimpleGraph V) : ℕ∞ := ⨅ (n : ℕ) (_ : ∃ c : V → Fin n, simple_graph_is_distance_two_coloring G c), (n : ℕ∞)
