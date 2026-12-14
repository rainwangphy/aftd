import AFTD.Prelude
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.ThreeMassSpringChainPencilDet
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# three_mass_odd_gap_chain_of_odd_gaps

Topic: classical_mechanics   Node: 1dc706d1e615

Provenance: helper lemma. serves three_mass_odd_gap_chain_contrast_inverse_square_attained and three_mass_odd_gap_chain_contrast_le_one_add_two_div (OP-3551): the explicit chain of three masses with prescribed odd gaps a, b

For odd natural numbers a, b ≤ D and a real r ≥ 1 with (a+b)^2 − a^2 ≤ r * (2 a^2) and 2 a^2 ≤ r * ((a+b)^2 − a^2), there are m : Fin 3 → ℝ and k : Fin 2 → ℝ with is_odd_gap_symmetric_spring_chain 2 D m k and spring_chain_contrast m k ≤ r.
-/

theorem three_mass_odd_gap_chain_of_odd_gaps (a b D : ℕ) (ha : Odd a) (hb : Odd b) (haD : a ≤ D) (hbD : b ≤ D)
    (r : ℝ) (hr : 1 ≤ r) (h1 : ((a : ℝ) + b) ^ 2 - (a : ℝ) ^ 2 ≤ r * (2 * (a : ℝ) ^ 2))
    (h2 : 2 * (a : ℝ) ^ 2 ≤ r * (((a : ℝ) + b) ^ 2 - (a : ℝ) ^ 2)) :
    ∃ (m : Fin 3 → ℝ) (k : Fin 2 → ℝ), is_odd_gap_symmetric_spring_chain 2 D m k ∧ spring_chain_contrast m k ≤ r := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.pos
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb.pos
  have hq : (0 : ℝ) < ((a : ℝ) + b) ^ 2 - (a : ℝ) ^ 2 := by nlinarith
  have ha2 : (0 : ℝ) < 2 * (a : ℝ) ^ 2 := by positivity
  have hM : (0 : ℝ) < 2 * (a : ℝ) ^ 2 / (((a : ℝ) + b) ^ 2 - (a : ℝ) ^ 2) := div_pos ha2 hq
  have hmpos : ∀ i : Fin 3, 0 < (![1, 2 * (a : ℝ) ^ 2 / (((a : ℝ) + b) ^ 2 - (a : ℝ) ^ 2), 1] : Fin 3 → ℝ) i := by
    intro i; fin_cases i
    · simp
    · simpa using hM
    · simp
  have hkpos : ∀ i : Fin 2, 0 < (![(a : ℝ) ^ 2, (a : ℝ) ^ 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp <;> positivity
  refine ⟨![1, 2 * (a : ℝ) ^ 2 / (((a : ℝ) + b) ^ 2 - (a : ℝ) ^ 2), 1], ![(a : ℝ) ^ 2, (a : ℝ) ^ 2],
    ⟨hmpos, hkpos, ?_, ?_, ![0, a, a + b], rfl, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro j
    rw [three_mass_spring_chain_pencil_det]
    fin_cases j
    · simp; ring
    · simp
      first | done | (field_simp; ring)
    · simp
      first | done | (field_simp; ring)
  · intro j; fin_cases j
    · exact ⟨a, ha, haD, by simp⟩
    · exact ⟨b, hb, hbD, by simp⟩
  · rw [spring_chain_contrast_le_iff _ _ hmpos hkpos]
    have hM1 : 2 * (a : ℝ) ^ 2 / (((a : ℝ) + b) ^ 2 - (a : ℝ) ^ 2) ≤ r := by
      rw [div_le_iff₀ hq]; exact h2
    have hM2 : 1 ≤ r * (2 * (a : ℝ) ^ 2 / (((a : ℝ) + b) ^ 2 - (a : ℝ) ^ 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ hq]; linarith
    have hrM : 2 * (a : ℝ) ^ 2 / (((a : ℝ) + b) ^ 2 - (a : ℝ) ^ 2) ≤
        r * (2 * (a : ℝ) ^ 2 / (((a : ℝ) + b) ^ 2 - (a : ℝ) ^ 2)) := by nlinarith
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> first | exact hr | exact hM1 | exact hM2 | exact hrM | linarith
    · intro i j
      have : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
      fin_cases i <;> fin_cases j <;> simp <;> nlinarith
