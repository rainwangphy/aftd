import AFTD.Prelude
import AFTD.Kb.Tcs.HasNeighborLocatingColoring

/-!
# has_neighbor_locating_coloring_of_valid_nl_coloring

Topic: graphs   Node: cb265939b61a

Provenance: helper lemma. step towards op_3874_hoffman_singleton_neighbor_locating_six

A proper coloring of a finite simple graph whose neighbor finset images separate any two vertices of the same color yields a neighbor-locating coloring.
-/

/-- A proper coloring whose neighbor finsets separate vertices of the same color is a neighbor-locating coloring. -/
theorem has_neighbor_locating_coloring_of_valid_nl_coloring
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (c : V → Fin k)
    (h_prop : ∀ u v, G.Adj u v → c u ≠ c v)
    (h_loc : ∀ u v, c u = c v → Finset.image c (G.neighborFinset u) = Finset.image c (G.neighborFinset v) → u = v) :
    has_neighbor_locating_coloring G k := by
  let C : G.Coloring (Fin k) := ⟨c, fun {u v} h => h_prop u v h⟩
  refine ⟨C, ?_⟩
  intro u v hc h
  apply h_loc u v hc
  change c '' G.neighborSet u = c '' G.neighborSet v at h
  apply Finset.coe_injective
  simpa only [Finset.coe_image, SimpleGraph.coe_neighborFinset] using h
