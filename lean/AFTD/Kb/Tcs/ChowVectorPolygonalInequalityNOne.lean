import AFTD.Prelude
import AFTD.Kb.Tcs.ChowPolygonalP
import AFTD.Kb.Tcs.BooleanAnalysisFourierCoeff
import AFTD.Kb.Tcs.ChowKnotB
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# chow_vector_polygonal_inequality_n_one

Topic: combinatorics   Node: 3f62b1d87e31

Provenance: formalization of a published result. Source: arXiv:2612.30196 Conjecture 1

For dimension n = 1, every function g : (Fin 1 → Bool) → ℝ bounded pointwise by |g x| ≤ 1 satisfies ∑ i : Fin 1, chow_polygonal_p (|BooleanAnalysis.fourierCoeff g {i}|) ≤ 1.
-/

open Nat

lemma chow_vector_polygonal_inequality_n_one_nat_binom_bound (k : ℕ) :
    2 * (k + 1) * 4 ^ k ≤ (2 * k + 1) * (k + 2) * k.centralBinom := by
  induction k with
  | zero =>
    simp [centralBinom]
  | succ k ih =>
    have h1 : 4 * (k + 2) ^ 2 ≤ 2 * (2 * k + 3) * (k + 3) := by
      nlinarith
    have hpos : 0 < (k + 1) * (k + 2) := by positivity
    apply Nat.le_of_mul_le_mul_right (c := (k + 1) * (k + 2)) _ hpos
    have hsucc : (k + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom :=
      succ_mul_centralBinom_succ k
    have hLHS : 2 * (k + 1 + 1) * 4 ^ (k + 1) * ((k + 1) * (k + 2)) =
        4 * (k + 2) ^ 2 * (2 * (k + 1) * 4 ^ k) := by
      calc 2 * (k + 1 + 1) * 4 ^ (k + 1) * ((k + 1) * (k + 2))
        _ = 2 * (k + 2) * (4 ^ k * 4) * (k + 1) * (k + 2) := by ring
        _ = 4 * (k + 2) ^ 2 * (2 * (k + 1) * 4 ^ k) := by ring
    have hRHS : (2 * (k + 1) + 1) * (k + 1 + 2) * (k + 1).centralBinom * ((k + 1) * (k + 2)) =
        2 * (2 * k + 3) * (k + 3) * ((2 * k + 1) * (k + 2) * k.centralBinom) := by
      calc (2 * (k + 1) + 1) * (k + 1 + 2) * (k + 1).centralBinom * ((k + 1) * (k + 2))
        _ = (2 * k + 3) * (k + 3) * ((k + 1) * (k + 1).centralBinom) * (k + 2) := by ring
        _ = (2 * k + 3) * (k + 3) * (2 * (2 * k + 1) * k.centralBinom) * (k + 2) := by rw [hsucc]
        _ = 2 * (2 * k + 3) * (k + 3) * ((2 * k + 1) * (k + 2) * k.centralBinom) := by ring
    rw [hLHS, hRHS]
    have h2 : 4 * (k + 2) ^ 2 * (2 * (k + 1) * 4 ^ k) ≤
        4 * (k + 2) ^ 2 * ((2 * k + 1) * (k + 2) * k.centralBinom) := by
      gcongr
    have h3 : 4 * (k + 2) ^ 2 * ((2 * k + 1) * (k + 2) * k.centralBinom) ≤
        2 * (2 * k + 3) * (k + 3) * ((2 * k + 1) * (k + 2) * k.centralBinom) := by
      gcongr
    exact h2.trans h3

lemma chow_vector_polygonal_inequality_n_one_knot_b_eq (k : ℕ) :
    chow_knot_b (2 * k + 1) = (k.centralBinom : ℝ) / (4 ^ k : ℝ) := by
  dsimp [chow_knot_b, centralBinom]
  have h2 : 2 * k / 2 = k := Nat.mul_div_right k zero_lt_two
  rw [h2]
  have h3 : (1 : ℤ) - (2 * (k : ℤ) + 1) = - (((2 * k : ℕ) : ℤ)) := by push_cast; ring
  rw [h3, zpow_neg, zpow_natCast]
  have h4 : (2 : ℝ) ^ (2 * k) = (4 ^ k : ℝ) := by
    rw [pow_mul]
    norm_num
  rw [h4, div_eq_inv_mul, mul_comm]

lemma chow_vector_polygonal_inequality_n_one_knot_b_pos (k : ℕ) : 0 < chow_knot_b (2 * k + 1) := by
  rw [chow_vector_polygonal_inequality_n_one_knot_b_eq]
  have hcb : 0 < (k.centralBinom : ℝ) := Nat.cast_pos.mpr (centralBinom_pos k)
  have hpw : 0 < (4 ^ k : ℝ) := by positivity
  exact div_pos hcb hpw

lemma chow_vector_polygonal_inequality_n_one_affine_bound (k : ℕ) (x : ℝ) (hx : x ≤ 1) :
    let j := 2 * k + 1
    let bj := chow_knot_b j
    let sj := 2 * (j + 1 : ℝ) / ((j : ℝ) * (j + 2 : ℝ) * bj)
    sj * x - 1 / (2 * (k : ℝ) + 3) ≤ 1 := by
  intro j bj sj
  have hbj : 0 < bj := chow_vector_polygonal_inequality_n_one_knot_b_pos k
  have hj : 0 < (j : ℝ) := by dsimp [j]; positivity
  have hj2 : 0 < (j : ℝ) + 2 := by dsimp [j]; positivity
  have hsj : 0 ≤ sj := by
    dsimp [sj]
    positivity
  have h1 : sj * x ≤ sj * 1 := by nlinarith
  rw [mul_one] at h1
  have hnb_nat := chow_vector_polygonal_inequality_n_one_nat_binom_bound k
  have hnb : (2 * (k + 1) * 4 ^ k : ℝ) ≤ ((2 * k + 1) * (k + 2) * k.centralBinom : ℝ) := by
    exact_mod_cast hnb_nat
  have hbeq : bj = (k.centralBinom : ℝ) / (4 ^ k : ℝ) :=
    chow_vector_polygonal_inequality_n_one_knot_b_eq k
  have hpw : 0 < (4 ^ k : ℝ) := by positivity
  have hnb2 : 2 * ((k : ℝ) + 1) ≤ (2 * (k : ℝ) + 1) * ((k : ℝ) + 2) * bj := by
    rw [hbeq]
    have : 2 * ((k : ℝ) + 1) = (2 * ((k : ℝ) + 1) * 4 ^ k) / 4 ^ k := by
      rw [mul_div_cancel_right₀ _ hpw.ne']
    rw [this]
    rw [div_le_iff₀ hpw]
    have hcast1 : (2 * ((k : ℝ) + 1) * 4 ^ k) = (2 * (k + 1) * 4 ^ k : ℝ) := by ring
    have hcast2 : (2 * (k : ℝ) + 1) * ((k : ℝ) + 2) * (k.centralBinom : ℝ) =
        ((2 * k + 1) * (k + 2) * k.centralBinom : ℝ) := by ring
    rw [hcast1, ← mul_div_assoc, div_mul_cancel₀ _ hpw.ne', hcast2]
    exact hnb
  let A := 2 * ((j : ℝ) + 1)
  let B := (j : ℝ) * ((j : ℝ) + 2) * bj
  let C := 2 * (k : ℝ) + 3
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hAC : A * C ≤ B * (C + 1) := by
    dsimp [A, B, C, j]
    push_cast
    have hc1 : 2 * (2 * (k : ℝ) + 1 + 1) * (2 * (k : ℝ) + 3) =
        (2 * (k : ℝ) + 3) * (4 * ((k : ℝ) + 1)) := by ring
    have hc2 : (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1 + 2) * bj * (2 * (k : ℝ) + 3 + 1) =
        (2 * (k : ℝ) + 3) * (2 * ((2 * (k : ℝ) + 1) * ((k : ℝ) + 2) * bj)) := by ring
    rw [hc1, hc2]
    nlinarith
  have hdiv : A / B - 1 / C ≤ 1 := by
    have h_sub : A / B - 1 / C = (A * C - B) / (B * C) := by
      rw [div_sub_div _ _ hBpos.ne' hCpos.ne']
      congr 1
      ring
    rw [h_sub]
    rw [div_le_one (by positivity)]
    linarith
  have hsj_eq : sj = A / B := rfl
  have hC_eq : 2 * (k : ℝ) + 3 = C := rfl
  rw [hsj_eq, hC_eq]
  linarith

lemma chow_vector_polygonal_inequality_n_one_p_le_one (x : ℝ) : chow_polygonal_p x ≤ 1 := by
  dsimp [chow_polygonal_p]
  split_ifs with h1 h2
  · linarith
  · linarith
  · apply Real.sSup_le
    · rintro y ⟨k, rfl⟩
      have hx : x ≤ 1 := by linarith
      exact chow_vector_polygonal_inequality_n_one_affine_bound k x hx
    · linarith

/-- Base case n = 1 of the Chow vector polygonal inequality (arXiv:2612.30196 Conjecture 1). -/
theorem chow_vector_polygonal_inequality_n_one
    (g : (Fin 1 → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∑ i : Fin 1, chow_polygonal_p (|BooleanAnalysis.fourierCoeff g {i}|) ≤ 1 := by
  rw [Fin.sum_univ_one]
  exact chow_vector_polygonal_inequality_n_one_p_le_one _
