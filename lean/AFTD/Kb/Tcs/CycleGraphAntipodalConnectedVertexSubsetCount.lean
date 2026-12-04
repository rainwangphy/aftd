import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.CycleGraphConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CycleAntipodalArcCountArithmetic

/-!
# cycle_graph_antipodal_connected_vertex_subset_count

Topic: graphs   Node: 4360770026ad

Provenance: helper lemma. Path and cycle connected-set counts for the bead decomposition toward arXiv:2612.00029, Conjecture 1.

In a cycle of order n≥2, the number of connected induced sets containing vertices 0 and floor(n/2) is 1+floor((n−1)^2/4).
-/

section
namespace CycleCut1491
theorem antipodal (k : ℕ) (hk : 2 ≤ k) :
    connected_vertex_subset_count_through_two (SimpleGraph.cycleGraph k)
      ⟨0,by omega⟩ ⟨k/2,by omega⟩ = 1+(k-1)*(k-1)/4 := by
  rw [two k hk ⟨k/2,by omega⟩ (by change 0<k/2; omega)]
  exact congrArg (1+·) (cycle_antipodal_arc_count_arithmetic k hk)


end CycleCut1491
end

theorem cycle_graph_antipodal_connected_vertex_subset_count (n : ℕ) (hn : 2 ≤ n) :
    connected_vertex_subset_count_through_two (SimpleGraph.cycleGraph n)
      ⟨0,by omega⟩ ⟨n/2,by omega⟩ = 1+(n-1)*(n-1)/4 := by exact CycleCut1491.antipodal n hn
