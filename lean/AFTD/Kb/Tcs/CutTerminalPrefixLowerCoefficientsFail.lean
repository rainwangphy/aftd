import AFTD.Prelude
import AFTD.Kb.Tcs.CutTerminalPrefixWeightedGapFormula
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cut_terminal_prefix_lower_coefficients_fail

Topic: graphs   Node: ccfe3f306f20

Provenance: helper lemma. Adaptive branch compression for OP-2743, arXiv:2612.00029.

For every a at least four and every natural coefficient q less than a−1, some bridge length l makes the rooted graph built from an a-cycle, l bridges and one final edge have strictly smaller N+qh than the competing terminal prefix with an (a+1)-cycle and l bridges.
-/

open CycleCut1491.Word in
theorem cut_terminal_prefix_lower_coefficients_fail (a : ℕ) (ha : 4≤a) (q : ℕ) (hq : q+1<a) :
    ∃ l : ℕ,
    let R := TerminalCore1491.along (first a (by omega)) l
    let H := close R 2 (by omega)
    let P := TerminalCore1491.along (first (a+1) (by omega)) l
    connected_vertex_subset_count H.graph + q*connected_vertex_subset_count_through H.graph H.root <
    connected_vertex_subset_count P.graph + q*connected_vertex_subset_count_through P.graph P.root := by
  let g : ℤ := x a+2-2*a+q*(x a+1-a)
  let l := g.toNat+1
  refine ⟨l,?_⟩
  dsimp only
  have h := cut_terminal_prefix_weighted_gap_formula a l ha (q:ℤ)
  dsimp only at h
  have hn : g<(l:ℤ) := by dsimp only [l]; omega
  have hneg : (1-(a:ℤ)+q) ≤ -1 := by omega
  have hh := mul_le_mul_of_nonneg_right hneg (show 0≤(l:ℤ) by positivity)
  have hz : g+(1-(a:ℤ)+q)*l<0 := by linarith only [hh,hn]
  dsimp only [g] at hz
  zify
  linarith only [h,hz]
