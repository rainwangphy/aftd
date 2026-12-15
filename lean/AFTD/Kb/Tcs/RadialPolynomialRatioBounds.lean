import AFTD.Prelude
import AFTD.Kb.Tcs.RadialTauRatioBounds
import AFTD.Kb.Tcs.Tau

/-!
# radial_polynomial_ratio_bounds

Topic: combinatorics   Node: e925122b3efa

Provenance: formalization of a published result. Source: arXiv:2612.17520 Lemma 2.2 (Constant distance potentials, cross-polytopes and tight spherical 5-designs)

For dimension d ≥ 2 and unequal positive radii r ≠ s, the transformed radial parameters A = tau((r/s)^3), B_2 = tau(tau(r)/tau(s)), and B_1 = tau((tau(r)^2 + 1/(d+2)) / (tau(s)^2 + 1/(d+2))) satisfy 4 * B_2^3 - 3 * B_2 < A and B_1 ≤ 2 * B_2^2 - 1.
-/

lemma radial_polynomial_ratio_bounds_part1_of_lt {r s : ℝ} (hs : 0 < s) (hsr : s < r) :
    let tau := fun t : ℝ => (t + t⁻¹) / 2
    let tr := tau r
    let ts := tau s
    let A := tau ((r / s) ^ 3)
    let B2 := tau (tr / ts)
    4 * B2 ^ 3 - 3 * B2 < A := by
  intro tau tr ts A B2
  have hr : 0 < r := hs.trans hsr
  have h_bounds : s / r < tr / ts ∧ tr / ts < r / s := radial_tau_ratio_bounds hs hsr
  have htr_pos : 0 < tr := by dsimp [tr, tau]; positivity
  have hts_pos : 0 < ts := by dsimp [ts, tau]; positivity
  have h_ratio_pos : 0 < tr / ts := div_pos htr_pos hts_pos
  have h_sr_pos : 0 < s / r := div_pos hs hr
  have h_rs_pos : 0 < r / s := div_pos hr hs
  have h_cube_lt : (tr / ts) ^ 3 < (r / s) ^ 3 :=
    pow_lt_pow_left₀ h_bounds.2 h_ratio_pos.le (by decide)
  have h_cube_gt : (s / r) ^ 3 < (tr / ts) ^ 3 :=
    pow_lt_pow_left₀ h_bounds.1 h_sr_pos.le (by decide)
  have h_sr_inv : (s / r) ^ 3 = ((r / s) ^ 3)⁻¹ := by
    rw [← inv_pow]
    congr 1
    exact (inv_div r s).symm
  rw [h_sr_inv] at h_cube_gt
  have h_cube_eq : 4 * B2 ^ 3 - 3 * B2 = tau ((tr / ts) ^ 3) := by
    dsimp [B2, tau]
    rw [← inv_pow]
    field_simp
    ring
  rw [h_cube_eq]
  have hw0 : ((r / s) ^ 3) ≠ 0 := (pow_pos h_rs_pos 3).ne'
  have hdiff : tau ((r / s) ^ 3) - tau ((tr / ts) ^ 3) =
      ((r / s) ^ 3 - (tr / ts) ^ 3) * ((r / s) ^ 3 * (tr / ts) ^ 3 - 1) /
      (2 * (r / s) ^ 3 * (tr / ts) ^ 3) := by
    dsimp [tau]
    field_simp
    ring
  have hnum1 : 0 < (r / s) ^ 3 - (tr / ts) ^ 3 := by linarith
  have hnum2 : 0 < (r / s) ^ 3 * (tr / ts) ^ 3 - 1 := by
    have h_prod : 1 < (r / s) ^ 3 * (tr / ts) ^ 3 := by
      have h1 : 1 = (r / s) ^ 3 * ((r / s) ^ 3)⁻¹ := by
        rw [mul_inv_cancel₀ hw0]
      rw [h1]
      exact mul_lt_mul_of_pos_left h_cube_gt (pow_pos h_rs_pos 3)
    linarith
  have hden : 0 < 2 * (r / s) ^ 3 * (tr / ts) ^ 3 := by positivity
  have hpos : 0 < tau ((r / s) ^ 3) - tau ((tr / ts) ^ 3) := by
    rw [hdiff]
    exact div_pos (mul_pos hnum1 hnum2) hden
  linarith

lemma radial_polynomial_ratio_bounds_tau_inv_eq (t : ℝ) :
    let tau := fun u : ℝ => (u + u⁻¹) / 2
    tau t⁻¹ = tau t := by
  intro tau
  dsimp [tau]
  rw [inv_inv, add_comm]

lemma radial_polynomial_ratio_bounds_tau_inv_symm {r s : ℝ} :
    let tau := fun u : ℝ => (u + u⁻¹) / 2
    tau ((s / r) ^ 3) = tau ((r / s) ^ 3) ∧
    tau (tau s / tau r) = tau (tau r / tau s) := by
  intro tau
  constructor
  · have : (s / r) ^ 3 = ((r / s) ^ 3)⁻¹ := by
      rw [← inv_pow]
      congr 1
      exact (inv_div r s).symm
    rw [this]
    exact radial_polynomial_ratio_bounds_tau_inv_eq ((r / s) ^ 3)
  · have : tau s / tau r = (tau r / tau s)⁻¹ := (inv_div (tau r) (tau s)).symm
    rw [this]
    exact radial_polynomial_ratio_bounds_tau_inv_eq (tau r / tau s)

lemma radial_polynomial_ratio_bounds_part1 {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    let tau := fun t : ℝ => (t + t⁻¹) / 2
    let tr := tau r
    let ts := tau s
    let A := tau ((r / s) ^ 3)
    let B2 := tau (tr / ts)
    4 * B2 ^ 3 - 3 * B2 < A := by
  intro tau tr ts A B2
  rcases lt_or_gt_of_ne hne with hrs | hsr
  · have h := radial_polynomial_ratio_bounds_part1_of_lt hr hrs
    have ⟨hA, hB2⟩ : tau ((s / r) ^ 3) = tau ((r / s) ^ 3) ∧
        tau (tau s / tau r) = tau (tau r / tau s) := radial_polynomial_ratio_bounds_tau_inv_symm
    dsimp [tau, tr, ts, A, B2] at *
    rw [hB2, hA] at h
    exact h
  · exact radial_polynomial_ratio_bounds_part1_of_lt hs hsr

lemma radial_polynomial_ratio_bounds_part2 (d : ℕ) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    let tau := fun t : ℝ => (t + t⁻¹) / 2
    let tr := tau r
    let ts := tau s
    let B1 := tau ((tr ^ 2 + 1 / ((d : ℝ) + 2)) / (ts ^ 2 + 1 / ((d : ℝ) + 2)))
    let B2 := tau (tr / ts)
    B1 ≤ 2 * B2 ^ 2 - 1 := by
  intro tau tr ts B1 B2
  have htr_pos : 0 < tr := by dsimp [tr, tau]; positivity
  have hts_pos : 0 < ts := by dsimp [ts, tau]; positivity
  have h_le : tau ((tr ^ 2 + 1 / ((d : ℝ) + 2)) / (ts ^ 2 + 1 / ((d : ℝ) + 2))) ≤
      tau (tr ^ 2 / ts ^ 2) := by
    have h_id : tau (tr ^ 2 / ts ^ 2) -
        tau ((tr ^ 2 + 1 / ((d : ℝ) + 2)) / (ts ^ 2 + 1 / ((d : ℝ) + 2))) =
        (1 / ((d : ℝ) + 2)) * (tr ^ 2 - ts ^ 2) ^ 2 *
        (tr ^ 2 + ts ^ 2 + 1 / ((d : ℝ) + 2)) /
        (2 * tr ^ 2 * ts ^ 2 * (tr ^ 2 + 1 / ((d : ℝ) + 2)) * (ts ^ 2 + 1 / ((d : ℝ) + 2))) := by
      dsimp [tau]
      field_simp
      ring
    have h_ge : 0 ≤ (1 / ((d : ℝ) + 2)) * (tr ^ 2 - ts ^ 2) ^ 2 *
        (tr ^ 2 + ts ^ 2 + 1 / ((d : ℝ) + 2)) /
        (2 * tr ^ 2 * ts ^ 2 * (tr ^ 2 + 1 / ((d : ℝ) + 2)) * (ts ^ 2 + 1 / ((d : ℝ) + 2))) := by
      positivity
    linarith
  have h_div_sq : tr ^ 2 / ts ^ 2 = (tr / ts) ^ 2 := (div_pow tr ts 2).symm
  rw [h_div_sq] at h_le
  have h_sq_eq : tau ((tr / ts) ^ 2) = 2 * B2 ^ 2 - 1 := by
    dsimp [B2, tau]
    rw [← inv_pow]
    field_simp
    ring
  linarith

/-- Radial polynomial ratio inequalities for the degree-three distance potential. -/
theorem radial_polynomial_ratio_bounds (d : ℕ) (hd : 2 ≤ d) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    let tau := fun t : ℝ => (t + t⁻¹) / 2
    let tr := tau r
    let ts := tau s
    let A := tau ((r / s) ^ 3)
    let B1 := tau ((tr ^ 2 + 1 / ((d : ℝ) + 2)) / (ts ^ 2 + 1 / ((d : ℝ) + 2)))
    let B2 := tau (tr / ts)
    4 * B2 ^ 3 - 3 * B2 < A ∧ B1 ≤ 2 * B2 ^ 2 - 1 := by
  have _ := hd
  intro tau tr ts A B1 B2
  exact ⟨radial_polynomial_ratio_bounds_part1 hr hs hne,
         radial_polynomial_ratio_bounds_part2 d hr hs⟩
