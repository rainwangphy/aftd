import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPackingColoring
import AFTD.Kb.Tcs.SimpleGraphIsPackingColorable

/-!
# completeGraph_one_packing_colorable

Topic: graphs   Node: dae14e9464fa

Provenance: helper lemma. folklore

The complete graph on one vertex is packing s-colorable for any sequence s of length 1.
-/

/-- The complete graph on one vertex is packing s-colorable for any sequence s of length 1. -/
theorem completeGraph_one_packing_colorable (s : Fin 1 → ℕ) :
    simple_graph_is_packing_colorable (SimpleGraph.completeGraph (Fin 1)) s := by
  use fun _ => 0
  intro u v _ huv
  exact False.elim (huv (Subsingleton.elim u v))
