import AFTD.Prelude
import AFTD.Kb.Tcs.GraphConductance
import AFTD.Kb.Tcs.ProperVertexSubsets
import AFTD.Kb.Tcs.GraphCut
import AFTD.Kb.Tcs.SetConductance
import AFTD.Kb.Tcs.GraphVol

/-!
# graph_conductance_k4

Topic: graphs   Node: 5106e676e6c2

Provenance: formalization of a published result. Source: arXiv:2612.13221, Section 1

The conductance of the complete graph on 4 vertices is equal to 2/3.
-/

private lemma graph_conductance_k4_rat_le_of_nat_le (C D : ℕ) (hD : 0 < D) (h : 2 * D ≤ 3 * C) :
    (2 : ℚ) / 3 ≤ (C : ℚ) / (D : ℚ) := by
  have hD' : (0 : ℚ) < (D : ℚ) := by positivity
  have h3 : (0 : ℚ) < 3 := by norm_num
  rw [div_le_div_iff₀ h3 hD']
  exact_mod_cast by omega

/-- The conductance of the complete graph K_4 is 2/3. -/
theorem graph_conductance_k4 :
    graph_conductance (⊤ : SimpleGraph (Fin 4)) = 2 / 3 := by
  have hmem : ({0, 1} : Finset (Fin 4)) ∈ proper_vertex_subsets (Fin 4) := by decide
  have hne : (proper_vertex_subsets (Fin 4)).Nonempty := ⟨{0, 1}, hmem⟩
  apply le_antisymm
  · unfold graph_conductance
    rw [dif_pos hne]
    have hcond : set_conductance (⊤ : SimpleGraph (Fin 4)) {0, 1} = 2 / 3 := by
      unfold set_conductance
      change (4 : ℚ) / (min 6 6 : ℕ) = 2 / 3
      norm_num
    rw [← hcond]
    exact Finset.inf'_le (set_conductance ⊤) hmem
  · unfold graph_conductance
    rw [dif_pos hne]
    apply Finset.le_inf'
    intro S hS
    unfold set_conductance
    have hD_pos : 0 < min (graph_vol (⊤ : SimpleGraph (Fin 4)) S) (graph_vol ⊤ Sᶜ) := by
      revert S hS
      decide
    have hD_le : 2 * min (graph_vol (⊤ : SimpleGraph (Fin 4)) S) (graph_vol ⊤ Sᶜ) ≤ 3 * graph_cut ⊤ S := by
      revert S hS
      decide
    exact graph_conductance_k4_rat_le_of_nat_le (graph_cut ⊤ S) (min (graph_vol ⊤ S) (graph_vol ⊤ Sᶜ)) hD_pos hD_le
