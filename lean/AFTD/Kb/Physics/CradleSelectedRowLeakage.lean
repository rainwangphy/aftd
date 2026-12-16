import AFTD.Prelude
import AFTD.Kb.Physics.CradleLocalizedPhasePolynomial
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cradle_selected_row_leakage

Topic: classical_mechanics   Node: 26eb5c6d2b05

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. At each j set C to the square root of 1+2∑ₖ(Rₖⱼ²+Tₖⱼ²). Square the given bound, interchange sums and use 2N+1≤3N.

On a finite set with nonnegative weights of sum ≤1 let 2N+1 row pairs each have combined weighted square sum ≤8, with N≥1. Let d>0. Suppose at each node |p|≤192C/(Nd)² whenever C≥1 bounds |R|+|T| there for all selected pairs. The weighted sum of p² is at most 10⁷/(N³d⁴).
-/

lemma cradle_selected_row_leakage_card_Icc (N : ℕ) :
    ((Finset.Icc (-(N:ℤ)) (N:ℤ)).card : ℝ) = 2 * (N : ℝ) + 1 := by
  have h : (-(N:ℤ)) ≤ (N:ℤ) + 1 := by omega
  have h2 := Int.card_Icc_of_le (-(N:ℤ)) (N:ℤ) h
  have h3 : (Finset.Icc (-(N:ℤ)) (N:ℤ)).card = 2 * N + 1 := by omega
  push_cast [h3]
  ring

lemma cradle_selected_row_leakage_abs_add_sq (a b : ℝ) : (|a| + |b|)^2 ≤ 2 * (a^2 + b^2) := by
  have : 0 ≤ (|a| - |b|)^2 := sq_nonneg _
  have h2 : |a|^2 = a^2 := sq_abs a
  have h3 : |b|^2 = b^2 := sq_abs b
  nlinarith

lemma cradle_selected_row_leakage_pj_sq {n N : ℕ} {d : ℝ}
    (S : Finset (Fin (n+1))) (p : Fin (n+1) → ℝ)
    (R T : ℤ → Fin (n+1) → ℝ)
    (leak : ∀ j ∈ S, ∀ C : ℝ, 1 ≤ C →
      (∀ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), |R k j|+|T k j| ≤ C) →
        |p j| ≤ 192*C/((N:ℝ)*d)^2)
    (j : Fin (n+1)) (hj : j ∈ S) :
    (p j)^2 ≤ 192^2 / ((N:ℝ)*d)^4 *
      (1 + 2 * ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), ((R k j)^2 + (T k j)^2)) := by
  set I := Finset.Icc (-(N:ℤ)) (N:ℤ)
  set Y := 1 + 2 * ∑ k ∈ I, ((R k j)^2 + (T k j)^2)
  have hsum_nonneg : 0 ≤ ∑ k ∈ I, ((R k j)^2 + (T k j)^2) :=
    Finset.sum_nonneg (fun k _ => by positivity)
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 ≤ Y := by linarith
  set C := Real.sqrt Y
  have hC1 : 1 ≤ C := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt Y := Real.sqrt_le_sqrt hY1
  have hCRT : ∀ k ∈ I, |R k j| + |T k j| ≤ C := by
    intro k hk
    have hle1 : ((R k j)^2 + (T k j)^2) ≤ ∑ k' ∈ I, ((R k' j)^2 + (T k' j)^2) := by
      apply Finset.single_le_sum (f := fun k' => (R k' j)^2 + (T k' j)^2)
      · intro k' _
        positivity
      · exact hk
    have hle2 : (|R k j| + |T k j|)^2 ≤ Y := by
      have h1 := cradle_selected_row_leakage_abs_add_sq (R k j) (T k j)
      linarith
    exact Real.le_sqrt_of_sq_le hle2
  have hleak := leak j hj C hC1 hCRT
  have hp_sq : (p j)^2 ≤ (192 * C / ((N:ℝ) * d)^2)^2 := by
    have h_abs : |p j|^2 ≤ (192 * C / ((N:ℝ) * d)^2)^2 := by
      nlinarith [abs_nonneg (p j)]
    rwa [sq_abs] at h_abs
  have hC_sq : C^2 = Y := Real.sq_sqrt hY0
  have h_alg : (192 * C / ((N:ℝ) * d)^2)^2 = 192^2 / ((N:ℝ) * d)^4 * Y := by
    have : ((N:ℝ) * d)^4 = (((N:ℝ) * d)^2)^2 := by ring
    rw [this]
    have : (192 * C / ((N:ℝ) * d)^2)^2 = (192 * C)^2 / (((N:ℝ) * d)^2)^2 := div_pow _ _ _
    rw [this]
    have : (192 * C)^2 = 192^2 * C^2 := mul_pow _ _ _
    rw [this, hC_sq]
    ring
  linarith

theorem cradle_selected_row_leakage {n N : ℕ} (pN : 1 ≤ N)
    {d : ℝ} (pd : 0 < d) (S : Finset (Fin (n+1))) (w p : Fin (n+1) → ℝ)
    (pw : ∀ j ∈ S, 0 ≤ w j) (sw : (∑ j ∈ S, w j) ≤ 1)
    (R T : ℤ → Fin (n+1) → ℝ)
    (en : ∀ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),
      (∑ j ∈ S, w j*((R k j)^2+(T k j)^2)) ≤ 8)
    (leak : ∀ j ∈ S, ∀ C : ℝ, 1 ≤ C →
      (∀ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), |R k j|+|T k j| ≤ C) →
        |p j| ≤ 192*C/((N:ℝ)*d)^2) :
    (∑ j ∈ S, w j*(p j)^2) ≤ 10^7/((N:ℝ)^3*d^4) := by
  set I := Finset.Icc (-(N:ℤ)) (N:ℤ)
  set K := 192^2 / ((N:ℝ)*d)^4
  have hK_nonneg : 0 ≤ K := by positivity
  have h_each : ∀ j ∈ S, w j * (p j)^2 ≤
      K * (w j + 2 * ∑ k ∈ I, w j * ((R k j)^2 + (T k j)^2)) := by
    intro j hj
    have hp := cradle_selected_row_leakage_pj_sq S p R T leak j hj
    have hwj := pw j hj
    have hmul : w j * (p j)^2 ≤ w j * (K * (1 + 2 * ∑ k ∈ I, ((R k j)^2 + (T k j)^2))) :=
      mul_le_mul_of_nonneg_left hp hwj
    have hid : w j * (K * (1 + 2 * ∑ k ∈ I, ((R k j)^2 + (T k j)^2))) =
        K * (w j + 2 * ∑ k ∈ I, w j * ((R k j)^2 + (T k j)^2)) := by
      calc w j * (K * (1 + 2 * ∑ k ∈ I, ((R k j)^2 + (T k j)^2)))
        _ = K * (w j * (1 + 2 * ∑ k ∈ I, ((R k j)^2 + (T k j)^2))) := by ring
        _ = K * (w j + 2 * (w j * ∑ k ∈ I, ((R k j)^2 + (T k j)^2))) := by ring
        _ = K * (w j + 2 * ∑ k ∈ I, w j * ((R k j)^2 + (T k j)^2)) := by rw [Finset.mul_sum]
    linarith
  have hsum1 : (∑ j ∈ S, w j * (p j)^2) ≤
      ∑ j ∈ S, K * (w j + 2 * ∑ k ∈ I, w j * ((R k j)^2 + (T k j)^2)) :=
    Finset.sum_le_sum h_each
  have hsum_eq : (∑ j ∈ S, K * (w j + 2 * ∑ k ∈ I, w j * ((R k j)^2 + (T k j)^2))) =
      K * ((∑ j ∈ S, w j) + 2 * ∑ k ∈ I, ∑ j ∈ S, w j * ((R k j)^2 + (T k j)^2)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  have h_inner : (∑ k ∈ I, ∑ j ∈ S, w j * ((R k j)^2 + (T k j)^2)) ≤ (I.card : ℝ) * 8 := by
    have h1 : (∑ k ∈ I, ∑ j ∈ S, w j * ((R k j)^2 + (T k j)^2)) ≤ ∑ k ∈ I, (8 : ℝ) :=
      Finset.sum_le_sum (fun k hk => en k hk)
    have h2 : (∑ k ∈ I, (8 : ℝ)) = (I.card : ℝ) * 8 := by simp [nsmul_eq_mul]
    linarith
  have h_card : (I.card : ℝ) = 2 * (N : ℝ) + 1 := cradle_selected_row_leakage_card_Icc N
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast pN
  have h_bracket : (∑ j ∈ S, w j) + 2 * ∑ k ∈ I, ∑ j ∈ S, w j * ((R k j)^2 + (T k j)^2) ≤ 49 * (N : ℝ) := by
    calc (∑ j ∈ S, w j) + 2 * ∑ k ∈ I, ∑ j ∈ S, w j * ((R k j)^2 + (T k j)^2)
      _ ≤ 1 + 2 * ((I.card : ℝ) * 8) := by linarith
      _ = 1 + 16 * (2 * (N : ℝ) + 1) := by rw [h_card]; ring
      _ = 32 * (N : ℝ) + 17 := by ring
      _ ≤ 49 * (N : ℝ) := by linarith
  have h_total : (∑ j ∈ S, w j * (p j)^2) ≤ K * (49 * (N : ℝ)) := by
    calc (∑ j ∈ S, w j * (p j)^2)
      _ ≤ K * ((∑ j ∈ S, w j) + 2 * ∑ k ∈ I, ∑ j ∈ S, w j * ((R k j)^2 + (T k j)^2)) := by
        rw [← hsum_eq]
        exact hsum1
      _ ≤ K * (49 * (N : ℝ)) := mul_le_mul_of_nonneg_left h_bracket hK_nonneg
  have hNd4 : ((N:ℝ) * d)^4 = (N:ℝ) * ((N:ℝ)^3 * d^4) := by ring
  have hK_unfold : K * (49 * (N : ℝ)) = (192^2 / ((N:ℝ) * ((N:ℝ)^3 * d^4))) * (49 * (N : ℝ)) := by
    dsimp [K]
    rw [hNd4]
  have hdiv : (192^2 / ((N:ℝ) * ((N:ℝ)^3 * d^4))) * (49 * (N : ℝ)) = (192^2 * 49) / ((N:ℝ)^3 * d^4) := by
    have : (N : ℝ) ≠ 0 := by linarith
    have : (N : ℝ)^3 * d^4 ≠ 0 := by positivity
    field_simp
  have h_final : (192^2 * 49) / ((N:ℝ)^3 * d^4) ≤ 10^7 / ((N:ℝ)^3 * d^4) := by
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith
