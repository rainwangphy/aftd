import AFTD.Prelude
import AFTD.Kb.Physics.ThreeMassOddGapChainOfOddGaps
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# three_mass_odd_gap_chain_contrast_le_one_add_two_div

Topic: classical_mechanics   Node: 9c20afa7f1e2

Provenance: original. Related work: Partial result on open problem OP-3551 (posed here on arXiv:2008.01685 (Phys. Rev. E 102, 023005 (2020), on mass-spring chains acting as a perfect Newton's cradle)): the first half of the conjecture (contrast at most 1 + C/D) for chains of three masses, with C = 2.

For every odd natural number D ≥ 3 there are m : Fin 3 → ℝ and k : Fin 2 → ℝ with is_odd_gap_symmetric_spring_chain 2 D m k and spring_chain_contrast m k ≤ 1 + 2 / D.
-/

theorem in1978_gap_pair (D : ℕ) (hD : Odd D) (h3 : 3 ≤ D) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ a ≤ D ∧ b ≤ D ∧ D * (a + b) ^ 2 ≤ (D + 2) * (2 * a ^ 2) + D * a ^ 2 ∧
      D * (2 * a ^ 2) + (D + 2) * a ^ 2 ≤ (D + 2) * (a + b) ^ 2 := by
  by_cases hD13 : D < 13
  · have hc : D = 3 ∨ D = 5 ∨ D = 7 ∨ D = 9 ∨ D = 11 := by
      obtain ⟨u, rfl⟩ := hD; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 1, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, 3, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, 5, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, 5, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, 5, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · have h13 : 13 ≤ D := by omega
    obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, t ^ 2 ≤ 3 * D ^ 2 + 4 * D ∧ 3 * D ^ 2 + 4 * D < (t + 1) ^ 2 :=
      ⟨Nat.sqrt (3 * D ^ 2 + 4 * D), Nat.sqrt_le' _, Nat.lt_succ_sqrt' _⟩
    obtain ⟨q, hq1, hq2⟩ : ∃ q : ℕ, 2 * q ≤ t ∧ t ≤ 2 * q + 1 := ⟨t / 2, by omega, by omega⟩
    have h_le : (2 * q) ^ 2 ≤ 3 * D ^ 2 + 4 * D := le_trans (Nat.pow_le_pow_left hq1 2) ht1
    have h_lt : 3 * D ^ 2 + 4 * D < (2 * q + 2) ^ 2 :=
      lt_of_lt_of_le ht2 (Nat.pow_le_pow_left (by omega) 2)
    have hup : q + 2 ≤ D := by
      by_contra hcon
      obtain ⟨e, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by omega⟩
      have he : e ≤ q := by omega
      have he12 : 12 ≤ e := by omega
      nlinarith [Nat.mul_le_mul he he, Nat.mul_le_mul he12 (le_refl e)]
    have hlow : D + 1 ≤ 2 * q := by
      by_contra hcon
      have h1 : 2 * q + 2 ≤ D + 2 := by omega
      have h2 := Nat.pow_le_pow_left h1 2
      nlinarith [Nat.mul_le_mul h13 h13]
    obtain ⟨b, hb⟩ : ∃ b, 2 * q = D + b := ⟨2 * q - D, by omega⟩
    have hbodd : Odd b := by
      obtain ⟨u, hu⟩ := hD
      exact ⟨q - u - 1, by omega⟩
    have hsq : 3 * D ^ 2 + 9 ≤ (2 * q) ^ 2 + 4 * D := by nlinarith
    refine ⟨D, b, hD, hbodd, le_rfl, by omega, ?_, ?_⟩
    · rw [← hb]
      nlinarith [Nat.mul_le_mul_left D h_le]
    · rw [← hb]
      nlinarith [Nat.mul_le_mul_left (D + 2) hsq]

theorem three_mass_odd_gap_chain_contrast_le_one_add_two_div (D : ℕ) (hD : Odd D) (h3 : 3 ≤ D) :
    ∃ (m : Fin 3 → ℝ) (k : Fin 2 → ℝ), is_odd_gap_symmetric_spring_chain 2 D m k ∧
      spring_chain_contrast m k ≤ 1 + 2 / (D : ℝ) := by
  obtain ⟨a, b, ha, hb, haD, hbD, h1, h2⟩ := in1978_gap_pair D hD h3
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have h1' : (D : ℝ) * ((a : ℝ) + b) ^ 2 ≤ ((D : ℝ) + 2) * (2 * (a : ℝ) ^ 2) + D * (a : ℝ) ^ 2 := by exact_mod_cast h1
  have h2' : (D : ℝ) * (2 * (a : ℝ) ^ 2) + ((D : ℝ) + 2) * (a : ℝ) ^ 2 ≤ ((D : ℝ) + 2) * ((a : ℝ) + b) ^ 2 := by exact_mod_cast h2
  refine three_mass_odd_gap_chain_of_odd_gaps a b D ha hb haD hbD (1 + 2 / (D : ℝ))
    (by have := div_pos (two_pos (α := ℝ)) hDpos; linarith) ?_ ?_
  · have e : (1 + 2 / (D : ℝ)) * (2 * (a : ℝ) ^ 2) = (((D : ℝ) + 2) * (2 * (a : ℝ) ^ 2)) / D := by field_simp
    rw [e, le_div_iff₀ hDpos]; linarith
  · have e : (1 + 2 / (D : ℝ)) * (((a : ℝ) + b) ^ 2 - (a : ℝ) ^ 2) = (((D : ℝ) + 2) * (((a : ℝ) + b) ^ 2 - (a : ℝ) ^ 2)) / D := by field_simp
    rw [e, le_div_iff₀ hDpos]; linarith
