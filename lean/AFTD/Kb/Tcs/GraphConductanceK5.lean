import AFTD.Prelude
import AFTD.Kb.Tcs.GraphConductance
import AFTD.Kb.Tcs.SetConductance
import AFTD.Kb.Tcs.ProperVertexSubsets
import AFTD.Kb.Tcs.GraphCut
import AFTD.Kb.Tcs.GraphVol

/-!
# graph_conductance_k5

Topic: graphs   Node: f5f60625d320

Provenance: formalization of a published result. Source: arXiv:2612.13221, Section 1

The conductance of the complete graph on 5 vertices is equal to 3/4.
-/

lemma graph_conductance_k5_rat_le_of_nat_le (C D : ℕ) (hD : 0 < D) (h : 3 * D ≤ 4 * C) :
    (3 : ℚ) / 4 ≤ (C : ℚ) / (D : ℚ) := by
  have hD' : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  rw [div_le_div_iff₀ (by norm_num) hD']
  have h' : (3 * D : ℚ) ≤ 4 * C := by exact_mod_cast h
  linarith

/-- The conductance of the complete graph K_5 is 3/4. -/
theorem graph_conductance_k5 :
    graph_conductance (⊤ : SimpleGraph (Fin 5)) = 3 / 4 := by
  have hmem : ({0, 1} : Finset (Fin 5)) ∈ proper_vertex_subsets (Fin 5) := by decide
  have hne : (proper_vertex_subsets (Fin 5)).Nonempty := ⟨{0, 1}, hmem⟩
  apply le_antisymm
  · unfold graph_conductance
    rw [dif_pos hne]
    have hcond : set_conductance (⊤ : SimpleGraph (Fin 5)) {0, 1} = 3 / 4 := by
      unfold set_conductance
      change (6 : ℚ) / (min 8 12 : ℕ) = 3 / 4
      norm_num
    rw [← hcond]
    exact Finset.inf'_le (set_conductance ⊤) hmem
  · unfold graph_conductance
    rw [dif_pos hne]
    apply Finset.le_inf'
    intro S hS
    unfold set_conductance
    have hD_pos : 0 < min (graph_vol (⊤ : SimpleGraph (Fin 5)) S) (graph_vol ⊤ Sᶜ) := by
      revert S hS
      decide
    have hD_le : 3 * min (graph_vol (⊤ : SimpleGraph (Fin 5)) S) (graph_vol ⊤ Sᶜ) ≤ 4 * graph_cut ⊤ S := by
      revert S hS
      decide
    exact graph_conductance_k5_rat_le_of_nat_le (graph_cut ⊤ S) (min (graph_vol ⊤ S) (graph_vol ⊤ Sᶜ)) hD_pos hD_le
