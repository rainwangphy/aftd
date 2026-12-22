import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsStarColoring

/-!
# simple_graph_star_chromatic_number

Topic: graphs   Node: 8d050d63a411

Provenance: formalization of a published result. Source: arXiv:2612.31272 Sec. 1

The star chromatic number of a simple graph G on vertex type V is the extended natural number in ℕ∞ defined as the infimum over all n : ℕ such that there exists a star coloring c : V → Fin n of G, evaluating to ⊤ if no finite coloring exists.
-/

/-- The star chromatic number is the infimum in ℕ∞ over color counts of star colorings. -/
noncomputable def simple_graph_star_chromatic_number {V : Type*} (G : SimpleGraph V) : ℕ∞ := ⨅ (n : ℕ) (_ : ∃ c : V → Fin n, simple_graph_is_star_coloring G c), (n : ℕ∞)
