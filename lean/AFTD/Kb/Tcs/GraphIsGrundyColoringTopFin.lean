import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsGrundyColoring
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# graph_is_grundy_coloring_top_fin

Topic: graphs   Node: 521f9aa9351c

Provenance: helper lemma. arXiv:2612.32930

For every natural number k, the identity coloring on the complete graph on Fin k is a Grundy coloring using k colors.
-/

/-- The complete graph on Fin k admits a Grundy coloring using k colors via the identity coloring. -/
theorem graph_is_grundy_coloring_top_fin (k : ℕ) :
    graph_is_grundy_coloring (⊤ : SimpleGraph (Fin k))
      (SimpleGraph.Coloring.mk id (fun {_ _} h => h)) := by
  constructor
  · intro j
    exact ⟨j, rfl⟩
  · intro v j hj
    refine ⟨j, ?_, rfl⟩
    simp only [SimpleGraph.top_adj]
    exact ne_of_gt hj
