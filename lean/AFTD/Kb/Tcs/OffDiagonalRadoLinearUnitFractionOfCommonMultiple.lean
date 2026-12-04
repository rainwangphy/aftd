import AFTD.Prelude
import AFTD.Kb.Tcs.LinearEquation
import AFTD.Kb.Tcs.UnitFractionEquation
import AFTD.Kb.Tcs.HasOffDiagonalRado

/-!
# off_diagonal_rado_linear_unit_fraction_of_common_multiple

Topic: combinatorics   Node: 93927a15743d

Provenance: helper lemma. arXiv:2612.02949 Lemma 2.4 -- Off-diagonal Rado numbers for equations with unit fractions

Let k, l ≥ 2. If m is an integer for which every 2-coloring of {1, ..., m} has a Red solution to L_k or a Blue solution to U_l, and L is a positive common multiple of all integers in {1, ..., m}, then every 2-coloring of {1, ..., L} has a Red solution to L_l or a Blue solution to U_k.
-/

/-- If m has the off-diagonal Rado property for (L_k, U_l) and L is a positive common multiple of 1, ..., m, then L has the off-diagonal Rado property for (L_l, U_k). -/
lemma off_diagonal_rado_linear_unit_fraction_of_common_multiple
    (k l m L : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (hL_pos : 0 < L)
    (hdvd : ∀ a ∈ Finset.Icc 1 m, a ∣ L)
    (hm : has_off_diagonal_rado (linear_equation k) (unit_fraction_equation l) m) :
    has_off_diagonal_rado (linear_equation l) (unit_fraction_equation k) L := by
  have _ := hk
  have _ := hl
  intro χ
  have h_div_mem : ∀ a ∈ Finset.Icc 1 m, L / a ∈ Finset.Icc 1 L := by
    intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    have ha_pos : 0 < a := ha.1
    refine ⟨Nat.div_pos (Nat.le_of_dvd hL_pos (hdvd a (by rw [Finset.mem_Icc]; exact ha))) ha_pos,
            Nat.div_le_self L a⟩
  let f : Finset.Icc 1 m → Finset.Icc 1 L := fun a => ⟨L / a.1, h_div_mem a.1 a.2⟩
  let χ_m : Finset.Icc 1 m → Bool := fun a => ! (χ (f a))
  rcases hm χ_m with (⟨x, hx_lin, hx_col⟩ | ⟨y, hy_ufrac, hy_col⟩)
  · right
    let y_L : Fin (k + 1) → Finset.Icc 1 L := fun i => f (x i)
    refine ⟨y_L, ?_, ?_⟩
    · unfold unit_fraction_equation
      dsimp [y_L, f]
      have h1 : ∀ i : Fin (k + 1), 1 / ((L / (x i).1 : ℕ) : ℚ) = ((x i).1 : ℚ) * (1 / (L : ℚ)) := by
        intro i
        rw [Rat.natCast_div L (x i).1 (hdvd (x i).1 (x i).2)]
        rw [one_div_div]
        rw [div_eq_mul_one_div]
      simp_rw [h1]
      rw [← Finset.sum_mul]
      have h_sum : (∑ i : Fin k, ((x i.castSucc).1 : ℚ)) = ((x (Fin.last k)).1 : ℚ) := by
        exact_mod_cast hx_lin
      rw [h_sum]
    · intro i
      dsimp [y_L, f]
      have hi := hx_col i
      dsimp [χ_m] at hi
      cases h : χ (f (x i))
      · rw [h] at hi; contradiction
      · rfl
  · left
    let x_L : Fin (l + 1) → Finset.Icc 1 L := fun i => f (y i)
    refine ⟨x_L, ?_, ?_⟩
    · unfold linear_equation
      dsimp [x_L, f]
      have h_rat : (∑ i : Fin l, ((L / (y i.castSucc).1 : ℕ) : ℚ)) = ((L / (y (Fin.last l)).1 : ℕ) : ℚ) := by
        have h1 : ∀ i : Fin (l + 1), ((L / (y i).1 : ℕ) : ℚ) = (L : ℚ) * (1 / ((y i).1 : ℚ)) := by
          intro i
          rw [Rat.natCast_div L (y i).1 (hdvd (y i).1 (y i).2), mul_one_div]
        simp_rw [h1]
        rw [← Finset.mul_sum]
        exact congrArg (HMul.hMul (L : ℚ)) hy_ufrac
      exact_mod_cast h_rat
    · intro i
      dsimp [x_L, f]
      have hi := hy_col i
      dsimp [χ_m] at hi
      cases h : χ (f (y i))
      · rfl
      · rw [h] at hi; contradiction
