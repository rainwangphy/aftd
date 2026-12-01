import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PBInstance3
import AFTD.Kb.GameTheoryEconomics.PbInstance3IsAlphaCore
import AFTD.Kb.GameTheoryEconomics.PbInstance3Cost
import AFTD.Kb.GameTheoryEconomics.PbInstance3Satisfaction

/-!
# pb_instance3_alpha_core_mono

Topic: social_choice   Node: 1a98b7032537

Provenance: formalization of a published result. Source: scout/2611-36520-a-tight-bound-on-the-approximate-core-for-participatory-bud.md:201

If alpha_1 <= alpha_2 and alpha_1 > 0, then any allocation S that is in the alpha_1-core of a three-voter participatory budgeting instance I is also in the alpha_2-core of I.
-/

/-- Monotonicity of the alpha-core with respect to the approximation factor alpha. -/
theorem pb_instance3_alpha_core_mono (I : PBInstance3) {α₁ α₂ : ℝ}
    (h_le : α₁ ≤ α₂) (h_pos : 0 < α₁) {S : Finset (Fin I.numProjects)}
    (hS : pb_instance3_is_alpha_core I α₁ S) : pb_instance3_is_alpha_core I α₂ S := by
  obtain ⟨hfeas, hcore⟩ := hS
  refine ⟨hfeas, ?_⟩
  intro Q hQ T hT
  have hcard : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hQ
  have hx : (0 : ℝ) ≤ (Q.card : ℝ) * I.budget := le_of_lt (mul_pos hcard I.budget_pos)
  have hden₁ : (0 : ℝ) < 3 * α₁ := by linarith
  have hkey : (Q.card : ℝ) * I.budget / (3 * α₂) ≤ (Q.card : ℝ) * I.budget / (3 * α₁) :=
    div_le_div_of_nonneg_left hx hden₁ (by linarith)
  exact hcore Q hQ T (le_trans hT hkey)
