import AFTD.Prelude
import AFTD.Kb.Tcs.WseptStaircaseLK

/-!
# wsept_level_window

Topic: approximation   Node: d72423d13d66

Provenance: helper lemma. OP-3624, integral WSEPT comparison and sharp independent three-wave lists. Related to arXiv:2611.30731, Theorem 3 and Lemma 4.

For q in (0,1/2] and an integer minimizer k at least two, the minimal level L is at least three, and L+1 lies between k(k−1) and k(k+1).
-/

private lemma wsept_level_window_eq (j : ℕ) (hj : 1 ≤ j) (q : ℝ) (hq : 0 < q) :
    let L := wsept_staircase_L_k j q
    L^2 - L * (1 + 1 / (j : ℝ)) = (j : ℝ) + 1 / (j : ℝ) + 1 / q := by
  intro L
  dsimp only [L, wsept_staircase_L_k]
  set a : ℝ := (1 + 1 / (j : ℝ)) / 2 with ha
  let s := Real.sqrt (a ^ 2 + (j : ℝ) + 1 / (j : ℝ) + 1 / q)
  change (a + s)^2 - (a + s) * (1 + 1 / (j : ℝ)) = (j : ℝ) + 1 / (j : ℝ) + 1 / q
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hj)
  have h_nonneg : 0 ≤ a ^ 2 + (j : ℝ) + 1 / (j : ℝ) + 1 / q := by positivity
  have hsqrt : s ^ 2 = a ^ 2 + (j : ℝ) + 1 / (j : ℝ) + 1 / q := Real.sq_sqrt h_nonneg
  have hsum : 1 + 1 / (j : ℝ) = 2 * a := by rw [ha]; ring
  rw [hsum]
  have hcalc : (a + s) ^ 2 - (a + s) * (2 * a) = s ^ 2 - a ^ 2 := by ring
  rw [hcalc, hsqrt]
  ring

private lemma wsept_level_window_pos (j : ℕ) (hj : 1 ≤ j) (q : ℝ) (_hq : 0 < q) :
    0 < wsept_staircase_L_k j q := by
  dsimp only [wsept_staircase_L_k]
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hj)
  have ha : 0 < (1 + 1 / (j : ℝ)) / 2 := by positivity
  have hsqrt : 0 ≤ Real.sqrt (((1 + 1 / (j : ℝ)) / 2) ^ 2 + (j : ℝ) + 1 / (j : ℝ) + 1 / q) := Real.sqrt_nonneg _
  linarith

private lemma wsept_level_window_poly_nonpos (j : ℕ) (hj : 2 ≤ j) (q : ℝ) (hq : 0 < q)
    {y : ℝ} (hy0 : 0 ≤ y) (hyle : y ≤ wsept_staircase_L_k j q) :
    y^2 - y * (1 + 1 / (j : ℝ)) - ((j : ℝ) + 1 / (j : ℝ) + 1 / q) ≤ 0 := by
  have hj1 : 1 ≤ j := le_trans (by norm_num) hj
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hj1)
  set L := wsept_staircase_L_k j q
  have hLpos : 0 < L := wsept_level_window_pos j hj1 q hq
  have heq : L^2 - L * (1 + 1 / (j : ℝ)) = (j : ℝ) + 1 / (j : ℝ) + 1 / q :=
    wsept_level_window_eq j hj1 q hq
  have hdpos : 0 < (j : ℝ) + 1 / (j : ℝ) + 1 / q := by positivity
  have hL_gt_c : 1 + 1 / (j : ℝ) < L := by
    have : L^2 = L * (1 + 1 / (j : ℝ)) + ((j : ℝ) + 1 / (j : ℝ) + 1 / q) := by linarith
    nlinarith
  have h1 : y - L ≤ 0 := by linarith
  have h2 : 0 ≤ y + L - (1 + 1 / (j : ℝ)) := by linarith
  have hPL : L^2 - L * (1 + 1 / (j : ℝ)) - ((j : ℝ) + 1 / (j : ℝ) + 1 / q) = 0 := by linarith
  have hdiff : y^2 - y * (1 + 1 / (j : ℝ)) - ((j : ℝ) + 1 / (j : ℝ) + 1 / q)
      = (L^2 - L * (1 + 1 / (j : ℝ)) - ((j : ℝ) + 1 / (j : ℝ) + 1 / q))
        + (y - L) * (y + L - (1 + 1 / (j : ℝ))) := by ring
  rw [hdiff, hPL, zero_add]
  exact mul_nonpos_of_nonpos_of_nonneg h1 h2

private lemma wsept_level_window_poly_nonpos_le_root (j : ℕ) (hj : 2 ≤ j) (q : ℝ) (hq : 0 < q)
    {y : ℝ} (hy0 : 0 ≤ y)
    (hP : y^2 - y * (1 + 1 / (j : ℝ)) - ((j : ℝ) + 1 / (j : ℝ) + 1 / q) ≤ 0) :
    y ≤ wsept_staircase_L_k j q := by
  have hj1 : 1 ≤ j := le_trans (by norm_num) hj
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hj1)
  set L := wsept_staircase_L_k j q
  have hLpos : 0 < L := wsept_level_window_pos j hj1 q hq
  have heq : L^2 - L * (1 + 1 / (j : ℝ)) = (j : ℝ) + 1 / (j : ℝ) + 1 / q :=
    wsept_level_window_eq j hj1 q hq
  have hdpos : 0 < (j : ℝ) + 1 / (j : ℝ) + 1 / q := by positivity
  have hL_gt_c : 1 + 1 / (j : ℝ) < L := by
    have : L^2 = L * (1 + 1 / (j : ℝ)) + ((j : ℝ) + 1 / (j : ℝ) + 1 / q) := by linarith
    nlinarith
  have hfactorpos : 0 < y + L - (1 + 1 / (j : ℝ)) := by linarith
  have hPL : L^2 - L * (1 + 1 / (j : ℝ)) - ((j : ℝ) + 1 / (j : ℝ) + 1 / q) = 0 := by linarith
  have hdiff : y^2 - y * (1 + 1 / (j : ℝ)) - ((j : ℝ) + 1 / (j : ℝ) + 1 / q)
      = (y - L) * (y + L - (1 + 1 / (j : ℝ))) := by
    have htmp : y^2 - y * (1 + 1 / (j : ℝ)) - ((j : ℝ) + 1 / (j : ℝ) + 1 / q)
        = (L^2 - L * (1 + 1 / (j : ℝ)) - ((j : ℝ) + 1 / (j : ℝ) + 1 / q))
          + (y - L) * (y + L - (1 + 1 / (j : ℝ))) := by ring
    rw [htmp, hPL, zero_add]
  rw [hdiff] at hP
  by_contra hnot
  have hyL : 0 < y - L := by linarith
  have hprodpos : 0 < (y - L) * (y + L - (1 + 1 / (j : ℝ))) := mul_pos hyL hfactorpos
  linarith

private lemma wsept_level_window_linear_le (j : ℕ) (hj : 2 ≤ j) (q : ℝ) (hq : 0 < q)
    {y : ℝ} (hy0 : 0 ≤ y) (hyle : y ≤ wsept_staircase_L_k j q) :
    y^2 - y ≤ (j : ℝ) + (y + 1) / (j : ℝ) + 1 / q := by
  have hP := wsept_level_window_poly_nonpos j hj q hq hy0 hyle
  have hident : y^2 - y - ((j : ℝ) + (y + 1) / (j : ℝ) + 1 / q)
      = y^2 - y * (1 + 1 / (j : ℝ)) - ((j : ℝ) + 1 / (j : ℝ) + 1 / q) := by
    field_simp
    ring
  linarith

theorem wsept_level_window (q : ℝ) (hq : 0 < q) (hu : q ≤ 1 / 2) (k : ℕ) (hk : 2 ≤ k)
    (hm : ∀ j : ℕ, 2 ≤ j → wsept_staircase_L_k k q ≤ wsept_staircase_L_k j q) :
    let L := wsept_staircase_L_k k q
    3 ≤ L ∧ (k : ℝ) * (k - 1 : ℝ) ≤ L + 1 ∧ L + 1 ≤ (k : ℝ) * (k + 1 : ℝ) := by
  intro L
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkpluspos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hqinv : (2 : ℝ) ≤ 1 / q := by
    rw [le_div_iff₀ hq]; linarith
  have hamgm : (4 : ℝ) ≤ (k : ℝ) + 4 / (k : ℝ) := by
    have hcalc : (k : ℝ) + 4 / (k : ℝ) - 4 = ((k : ℝ) - 2)^2 / (k : ℝ) := by
      field_simp [hkpos.ne']; ring
    have hnonneg : 0 ≤ ((k : ℝ) - 2)^2 / (k : ℝ) := by positivity
    linarith
  have hP3 : (3 : ℝ)^2 - (3 : ℝ) * (1 + 1 / (k : ℝ)) -
      ((k : ℝ) + 1 / (k : ℝ) + 1 / q) ≤ 0 := by
    have htarget : (3 : ℝ)^2 - (3 : ℝ) * (1 + 1 / (k : ℝ)) -
        ((k : ℝ) + 1 / (k : ℝ) + 1 / q) = 6 - ((k : ℝ) + 4 / (k : ℝ) + 1 / q) := by ring
    rw [htarget]; linarith
  have h3L : 3 ≤ L := by
    have := wsept_level_window_poly_nonpos_le_root k hk q hq (by norm_num : (0:ℝ) ≤ 3) hP3
    simpa [L] using this
  have hLnonneg : 0 ≤ L := by linarith
  have hLeq : L^2 - L = (k : ℝ) + (L + 1) / (k : ℝ) + 1 / q := by
    have heq := wsept_level_window_eq k hk1 q hq
    change L^2 - L * (1 + 1 / (k : ℝ)) = (k : ℝ) + 1 / (k : ℝ) + 1 / q at heq
    calc
      L^2 - L = (L^2 - L * (1 + 1 / (k : ℝ))) + L / (k : ℝ) := by ring
      _ = ((k : ℝ) + 1 / (k : ℝ) + 1 / q) + L / (k : ℝ) := by rw [heq]
      _ = (k : ℝ) + (L + 1) / (k : ℝ) + 1 / q := by ring
  have hlin_next := wsept_level_window_linear_le (k + 1) (by omega) q hq hLnonneg
    (hm (k + 1) (by omega))
  simp only [Nat.cast_add, Nat.cast_one] at hlin_next
  have hcomp_next : (L + 1) / (k : ℝ) ≤ 1 + (L + 1) / ((k : ℝ) + 1) := by
    linarith
  have hdiff_next : (L + 1) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 := by
    have hident : (L + 1) / (k : ℝ) - (L + 1) / ((k : ℝ) + 1)
        = (L + 1) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp [hkpos.ne', hkpluspos.ne']
      ring
    linarith
  have hden_next_pos : 0 < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  have hupper : L + 1 ≤ (k : ℝ) * (k + 1 : ℝ) := by
    have := (div_le_iff₀ hden_next_pos).mp hdiff_next
    nlinarith
  have hlower : (k : ℝ) * (k - 1 : ℝ) ≤ L + 1 := by
    by_cases hk2 : k = 2
    · subst k
      norm_num
      linarith
    · have hk3 : 3 ≤ k := by omega
      let j : ℕ := k - 1
      have hj2 : 2 ≤ j := by dsimp [j]; omega
      have hjcast : (j : ℝ) = (k : ℝ) - 1 := by
        dsimp [j]
        exact Nat.cast_pred (by omega : 0 < k)
      have hlin_prev := wsept_level_window_linear_le j hj2 q hq hLnonneg (hm j hj2)
      rw [hjcast] at hlin_prev
      have hcomp_prev : 1 + (L + 1) / (k : ℝ) ≤ (L + 1) / ((k : ℝ) - 1) := by
        linarith
      have hkm1pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
        linarith
      have hdiff_prev : 1 ≤ (L + 1) / (((k : ℝ) - 1) * (k : ℝ)) := by
        have hident : (L + 1) / ((k : ℝ) - 1) - (L + 1) / (k : ℝ)
            = (L + 1) / (((k : ℝ) - 1) * (k : ℝ)) := by
          field_simp [hkm1pos.ne', hkpos.ne']
          ring
        linarith
      have hden_prev_pos : 0 < ((k : ℝ) - 1) * (k : ℝ) := by positivity
      have := (le_div_iff₀ hden_prev_pos).mp hdiff_prev
      have hprod_eq : ((k : ℝ) - 1) * (k : ℝ) = (k : ℝ) * (k - 1 : ℝ) := by ring
      rw [hprod_eq] at this
      simpa [one_mul] using this
  exact ⟨h3L, hlower, hupper⟩
