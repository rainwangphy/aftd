import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsAcyclicColoring

/-!
# simple_graph_acyclic_chromatic_number

Topic: graphs   Node: f07f2252b289

Provenance: formalization of a published result. Source: arXiv:2612.31272 Sec. 1

The acyclic chromatic number of a simple graph G on vertex type V is the extended natural number in ℕ∞ defined as the infimum over all n : ℕ such that there exists an acyclic coloring c : V → Fin n of G, evaluating to ⊤ if no finite coloring exists.
-/

/-- The acyclic chromatic number is the infimum in ℕ∞ over color counts of acyclic colorings. -/
noncomputable def simple_graph_acyclic_chromatic_number {V : Type*} (G : SimpleGraph V) : ℕ∞ := ⨅ (n : ℕ) (_ : ∃ c : V → Fin n, simple_graph_is_acyclic_coloring G c), (n : ℕ∞)
