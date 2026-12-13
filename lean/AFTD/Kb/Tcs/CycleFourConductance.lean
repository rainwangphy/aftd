import AFTD.Prelude
import AFTD.Kb.Tcs.GraphConductance
import AFTD.Kb.Tcs.SetConductance
import AFTD.Kb.Tcs.ProperVertexSubsets
import AFTD.Kb.Tcs.GraphCut
import AFTD.Kb.Tcs.GraphVol
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation

/-!
# cycle_four_conductance

Topic: graphs   Node: 14e61af301d5

Provenance: formalization of a published result. Source: arXiv:2612.13221 Lemma 2.3

The conductance of the 4-cycle graph cycleGraph 4 is equal to 1/2.
-/

lemma cycle_four_conductance_rat_le_of_nat_le (A B : ℕ) (hB : 0 < B) (h : B ≤ 2 * A) :
    (1 : ℚ) / 2 ≤ (A : ℚ) / (B : ℚ) := by
  rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hB)]
  exact_mod_cast by omega

/-- The conductance of the 4-cycle graph cycleGraph 4 is equal to 1/2. -/
theorem cycle_four_conductance :
    graph_conductance (SimpleGraph.cycleGraph 4) = 1 / 2 := by
  have hmem : ({0, 1} : Finset (Fin 4)) ∈ proper_vertex_subsets (Fin 4) := by decide
  have hne : (proper_vertex_subsets (Fin 4)).Nonempty := ⟨{0, 1}, hmem⟩
  apply le_antisymm
  · unfold graph_conductance
    rw [dif_pos hne]
    have hcond : set_conductance (SimpleGraph.cycleGraph 4) {0, 1} = 1 / 2 := by
      unfold set_conductance
      change (2 : ℚ) / (min 4 4 : ℕ) = 1 / 2
      norm_num
    rw [← hcond]
    exact Finset.inf'_le (set_conductance (SimpleGraph.cycleGraph 4)) hmem
  · unfold graph_conductance
    rw [dif_pos hne]
    apply Finset.le_inf'
    intro S hS
    unfold set_conductance
    have hD_pos : 0 < min (graph_vol (SimpleGraph.cycleGraph 4) S) (graph_vol (SimpleGraph.cycleGraph 4) Sᶜ) := by
      revert S hS
      decide
    have hD_le : min (graph_vol (SimpleGraph.cycleGraph 4) S) (graph_vol (SimpleGraph.cycleGraph 4) Sᶜ) ≤
        2 * graph_cut (SimpleGraph.cycleGraph 4) S := by
      revert S hS
      decide
    exact cycle_four_conductance_rat_le_of_nat_le
      (graph_cut (SimpleGraph.cycleGraph 4) S)
      (min (graph_vol (SimpleGraph.cycleGraph 4) S) (graph_vol (SimpleGraph.cycleGraph 4) Sᶜ))
      hD_pos hD_le
