import AFTD.Prelude
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.ThreeMassSpringChainPencilDet
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# three_mass_odd_gap_chain_contrast_lower_bound

Topic: classical_mechanics   Node: 15f4cfa3e978

Provenance: original. Related work: Partial result on open problem OP-3551, which is posed here on arXiv:2008.01685 (Phys. Rev. E 102, 023005 (2020), on mass-spring chains acting as a perfect Newton's cradle); the paper gives the odd-gap inverse construction but no bound on the contrast of masses and springs.

For every natural number D, every m : Fin 3 → ℝ and every k : Fin 2 → ℝ: if is_odd_gap_symmetric_spring_chain 2 D m k (a reflection-symmetric chain of three positive masses and two positive springs whose two frequency gaps are odd natural numbers at most D), then 1 + 1 / (2 * D^2) ≤ spring_chain_contrast m k.
-/

theorem in1978_odd_sq (a b : ℕ) (ha : Odd a) (hb : Odd b) : ((a : ℤ) + b) ^ 2 - 3 * (a : ℤ) ^ 2 ≠ 0 := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  intro h
  push_cast at h
  have h2 : 4 * ((u : ℤ) + v + 1) ^ 2 = 12 * ((u : ℤ) * u + u) + 3 := by linear_combination h
  generalize ((u : ℤ) + v + 1) ^ 2 = p at h2
  generalize (u : ℤ) * u + u = q at h2
  omega

theorem in1978_ratio (D : ℕ) (m : Fin 3 → ℝ) (k : Fin 2 → ℝ) (h : is_odd_gap_symmetric_spring_chain 2 D m k) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ a ≤ D ∧ b ≤ D ∧ (((a : ℝ) + b) ^ 2 - (a : ℝ) ^ 2) * m 1 = 2 * (a : ℝ) ^ 2 * m 0 := by
  obtain ⟨hm, hk, hms, hks, ω, h0, hdet, hgap⟩ := h
  obtain ⟨a, ha, haD, hga⟩ := hgap 0
  obtain ⟨b, hb, hbD, hgb⟩ := hgap 1
  have e1 : ω 1 = a := by simpa [h0] using hga
  have e2 : ω 2 = a + b := by
    have : ω 2 - ω 1 = b := by simpa using hgb
    linarith
  have hm2 : m 2 = m 0 := hms 0
  have hk1 : k 1 = k 0 := hks 0
  have d1 := hdet 1
  have d2 := hdet 2
  rw [three_mass_spring_chain_pencil_det, e1, hm2, hk1] at d1
  rw [three_mass_spring_chain_pencil_det, e2, hm2, hk1] at d2
  have hM0 := hm 0
  have hM1 := hm 1
  have hK := hk 0
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.pos
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb.pos
  refine ⟨a, b, ha, hb, haD, hbD, ?_⟩
  generalize m 0 = M0 at *
  generalize m 1 = M1 at *
  generalize k 0 = K at *
  generalize (a : ℝ) = x at *
  generalize (b : ℝ) = y at *
  have hs : x ^ 2 < (x + y) ^ 2 := by nlinarith
  have f1 : x ^ 2 * ((K - x ^ 2 * M0) * (x ^ 2 * M1 * M0 - K * (2 * M0 + M1))) = 0 := by linear_combination d1
  have f2 : (x + y) ^ 2 * ((K - (x + y) ^ 2 * M0) * ((x + y) ^ 2 * M1 * M0 - K * (2 * M0 + M1))) = 0 := by linear_combination d2
  have hx2 : x ^ 2 ≠ 0 := by positivity
  have hs2 : (x + y) ^ 2 ≠ 0 := by positivity
  have g1 := (mul_eq_zero.1 f1).resolve_left hx2
  have g2 := (mul_eq_zero.1 f2).resolve_left hs2
  have hx2p : 0 < x ^ 2 := by positivity
  rcases mul_eq_zero.1 g1 with A | B
  · rcases mul_eq_zero.1 g2 with A2 | B2
    · exfalso
      have : ((x + y) ^ 2 - x ^ 2) * M0 = 0 := by linear_combination A - A2
      rcases mul_eq_zero.1 this with h | h <;> linarith
    · have : M0 * (((x + y) ^ 2 - x ^ 2) * M1 - 2 * x ^ 2 * M0) = 0 := by
        linear_combination B2 + (2 * M0 + M1) * A
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
  · rcases mul_eq_zero.1 g2 with A2 | B2
    · exfalso
      have e : M0 * (x ^ 2 * M1 - (x + y) ^ 2 * (2 * M0 + M1)) = 0 := by
        linear_combination B + (2 * M0 + M1) * A2
      rcases mul_eq_zero.1 e with h | h
      · linarith
      · nlinarith [mul_pos hx2p hM0, mul_pos (sub_pos.2 hs) hM1, mul_pos (sub_pos.2 hs) hM0]
    · exfalso
      have e : ((x + y) ^ 2 - x ^ 2) * (M1 * M0) = 0 := by linear_combination B2 - B
      rcases mul_eq_zero.1 e with h | h
      · linarith
      · nlinarith [mul_pos hM1 hM0]

theorem three_mass_odd_gap_chain_contrast_lower_bound (D : ℕ) (m : Fin 3 → ℝ) (k : Fin 2 → ℝ)
    (h : is_odd_gap_symmetric_spring_chain 2 D m k) :
    1 + 1 / (2 * (D : ℝ) ^ 2) ≤ spring_chain_contrast m k := by
  obtain ⟨a, b, ha, hb, haD, hbD, e⟩ := in1978_ratio D m k h
  have hM0 := h.1 0
  have hM1 := h.1 1
  have hz := in1978_odd_sq a b ha hb
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.pos
  have haD' : (a : ℝ) ≤ D := by exact_mod_cast haD
  have hD2 : (a : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by nlinarith
  have ha2 : (0 : ℝ) < 2 * (a : ℝ) ^ 2 := by positivity
  have hstep : 1 / (2 * (D : ℝ) ^ 2) ≤ 1 / (2 * (a : ℝ) ^ 2) :=
    one_div_le_one_div_of_le ha2 (by linarith)
  have hc01 : m 0 / m 1 ≤ spring_chain_contrast m k :=
    (le_ciSup (Finite.bddAbove_range fun p : Fin 3 × Fin 3 => m p.1 / m p.2) (0, 1)).trans (le_max_left _ _)
  have hc10 : m 1 / m 0 ≤ spring_chain_contrast m k :=
    (le_ciSup (Finite.bddAbove_range fun p : Fin 3 × Fin 3 => m p.1 / m p.2) (1, 0)).trans (le_max_left _ _)
  have ez : (((((a : ℤ) + b) ^ 2 - 3 * (a : ℤ) ^ 2 : ℤ)) : ℝ) * m 1 = 2 * (a : ℝ) ^ 2 * (m 0 - m 1) := by
    push_cast; linear_combination e
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hz1 : ((((a : ℤ) + b) ^ 2 - 3 * (a : ℤ) ^ 2 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have h1 : 2 * (a : ℝ) ^ 2 * (m 0 - m 1) ≤ - m 1 := by rw [← ez]; nlinarith
    refine le_trans ?_ hc10
    rw [le_div_iff₀ hM0]
    have : (1 + 1 / (2 * (a : ℝ) ^ 2)) * m 0 ≤ m 1 := by
      have h2 : (1 + 1 / (2 * (a : ℝ) ^ 2)) * m 0 = (2 * (a : ℝ) ^ 2 * m 0 + m 0) / (2 * (a : ℝ) ^ 2) := by
        field_simp
      rw [h2, div_le_iff₀ ha2]
      nlinarith
    nlinarith
  · have hz1 : (1 : ℝ) ≤ ((((a : ℤ) + b) ^ 2 - 3 * (a : ℤ) ^ 2 : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hpos
    have h1 : m 1 ≤ 2 * (a : ℝ) ^ 2 * (m 0 - m 1) := by rw [← ez]; nlinarith
    refine le_trans ?_ hc01
    rw [le_div_iff₀ hM1]
    have : (1 + 1 / (2 * (a : ℝ) ^ 2)) * m 1 ≤ m 0 := by
      have h2 : (1 + 1 / (2 * (a : ℝ) ^ 2)) * m 1 = (2 * (a : ℝ) ^ 2 * m 1 + m 1) / (2 * (a : ℝ) ^ 2) := by
        field_simp
      rw [h2, div_le_iff₀ ha2]
      nlinarith
    nlinarith
