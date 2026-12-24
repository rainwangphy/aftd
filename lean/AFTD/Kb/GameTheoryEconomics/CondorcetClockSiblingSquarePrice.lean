import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSiblingPairPrice

/-!
# condorcet_clock_sibling_square_price

Topic: social_choice   Node: 9b272002c6a7

Provenance: helper lemma. OP-4157, IN-2719. See state/campaigns/condorcet_four_tools/clock_screen.md.

In a finite nonnegative mixture with survival a and inactive mass b between zero and a, let u be mean readiness a−b. If the readiness-weighted means of a−x and b−y are s and t, with x≥y≥0, the mean fourth-power difference pays the tangent times u plus (4/3)u(xs²+yt²).
-/

theorem condorcet_clock_sibling_square_price {Ω : Type*} [Fintype Ω]
    (w a b : Ω → ℝ) (x y u s t : ℝ)
    (hy : 0 ≤ y) (hx : y ≤ x)
    (nonneg : ∀ i, 0 ≤ w i ∧ 0 ≤ b i ∧ b i ≤ a i)
    (mass : ∑ i, w i * (a i-b i) = u)
    (first : ∑ i, w i * (a i-b i) * (a i-x) = u*s)
    (second : ∑ i, w i * (a i-b i) * (b i-y) = u*t) :
    u * ((x+y)*(x^2+y^2) + (3*x^2+2*x*y+y^2)*s +
      (x^2+2*x*y+3*y^2)*t + 4/3*(x*s^2+y*t^2)) ≤
      ∑ i, w i*(a i^4-b i^4) := by
  let P : Ω → ℝ := fun i =>
    (x+y)*(x^2+y^2) +
    (3*x^2+2*x*y+y^2)*(a i-x) +
    (x^2+2*x*y+3*y^2)*(b i-y) +
    4/3*(x*(a i-x)^2 + y*(b i-y)^2)
  have hx0 : 0 ≤ x := le_trans hy hx
  have hpoint : ∀ i, w i * ((a i - b i) * P i) ≤ w i * (a i^4 - b i^4) := by
    intro i
    have hbi0 : 0 ≤ b i := (nonneg i).2.1
    have hab : b i ≤ a i := (nonneg i).2.2
    have hai0 : 0 ≤ a i := le_trans hbi0 hab
    have hdiff : 0 ≤ a i - b i := sub_nonneg.mpr hab
    have hwi : 0 ≤ w i := (nonneg i).1
    have hR : 0 ≤ (a i - b i) *
        (2*a i*(a i-x)^2 + 2*b i*(b i-y)^2
          + ((a i-x)+(b i-y))^2 * (a i+b i+2*(x+y))) := by
      apply mul_nonneg hdiff
      apply add_nonneg
      · apply add_nonneg
        · exact mul_nonneg (mul_nonneg (by norm_num) hai0) (sq_nonneg _)
        · exact mul_nonneg (mul_nonneg (by norm_num) hbi0) (sq_nonneg _)
      · apply mul_nonneg (sq_nonneg _)
        apply add_nonneg
        · exact add_nonneg hai0 hbi0
        · exact mul_nonneg (by norm_num) (add_nonneg hx0 hy)
    have hid : 3 * (a i ^ 4 - b i ^ 4 - (a i - b i) * P i) =
      (a i - b i) * (2 * a i * (a i - x) ^ 2 + 2 * b i * (b i - y) ^ 2
          + ((a i - x) + (b i - y)) ^ 2 * (a i + b i + 2 * (x + y))) := by
      simp only [P]
      ring
    have h3nonneg : 0 ≤ 3 * (a i ^ 4 - b i ^ 4 - (a i - b i)*P i) := by
      rw [hid]
      exact hR
    have hD : 0 ≤ a i ^ 4 - b i ^ 4 - (a i - b i)*P i := by linarith
    have hle : (a i - b i) * P i ≤ a i^4 - b i^4 := by linarith
    exact mul_le_mul_of_nonneg_left hle hwi
  have hsum_point : ∑ i, w i * ((a i - b i) * P i) ≤ ∑ i, w i * (a i^4 - b i^4) :=
    Finset.sum_le_sum (fun i _ => hpoint i)
  let lam : Ω → ℝ := fun i => w i * (a i - b i)
  have hlam_nonneg : ∀ i, 0 ≤ lam i := by
    intro i
    exact mul_nonneg (nonneg i).1 (sub_nonneg.mpr (nonneg i).2.2)
  have hmass_lam : ∑ i, lam i = u := by
    simpa [lam] using mass
  let SA2 : ℝ := ∑ i, lam i * (a i - x)^2
  let SB2 : ℝ := ∑ i, lam i * (b i - y)^2
  have hCA : (∑ i, lam i * (a i - x))^2 ≤ (∑ i, lam i) * SA2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ)
      (r := fun i => lam i * (a i - x))
      (f := lam)
      (g := fun i => lam i * (a i - x)^2)
      (by intro i _; exact hlam_nonneg i)
      (by intro i _; exact mul_nonneg (hlam_nonneg i) (sq_nonneg _))
      (by intro i _; rw [show (lam i * (a i - x))^2 = lam i * (lam i * (a i - x)^2) by ring])
    simpa [SA2] using h
  have hsumA : ∑ i, lam i * (a i - x) = u * s := by
    simpa [lam] using first
  have hCB : (∑ i, lam i * (b i - y))^2 ≤ (∑ i, lam i) * SB2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ)
      (r := fun i => lam i * (b i - y))
      (f := lam)
      (g := fun i => lam i * (b i - y)^2)
      (by intro i _; exact hlam_nonneg i)
      (by intro i _; exact mul_nonneg (hlam_nonneg i) (sq_nonneg _))
      (by intro i _; rw [show (lam i * (b i - y))^2 = lam i * (lam i * (b i - y)^2) by ring])
    simpa [SB2] using h
  have hsumB : ∑ i, lam i * (b i - y) = u * t := by
    simpa [lam] using second
  have hu_nonneg : 0 ≤ u := by
    rw [← mass]
    exact Finset.sum_nonneg (fun i _ => hlam_nonneg i)
  have hSA : u * s ^ 2 ≤ SA2 := by
    by_cases hu0 : u = 0
    · have hsum0 : ∑ i, lam i = 0 := by rw [hmass_lam, hu0]
      have hall0 : ∀ i ∈ (Finset.univ : Finset Ω), lam i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hlam_nonneg i)).mp hsum0
      have hzero : SA2 = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [show lam i = 0 from hall0 i (Finset.mem_univ i)]
        ring
      rw [hu0, hzero]
      simp
    · have hu_pos : 0 < u := lt_of_le_of_ne hu_nonneg (Ne.symm hu0)
      have hC : (u * s)^2 ≤ u * SA2 := by
        simpa [hmass_lam, hsumA] using hCA
      have hmul : u * (u * s^2) ≤ u * SA2 := by nlinarith [hC]
      exact le_of_mul_le_mul_left hmul hu_pos
  have hSB : u * t ^ 2 ≤ SB2 := by
    by_cases hu0 : u = 0
    · have hsum0 : ∑ i, lam i = 0 := by rw [hmass_lam, hu0]
      have hall0 : ∀ i ∈ (Finset.univ : Finset Ω), lam i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hlam_nonneg i)).mp hsum0
      have hzero : SB2 = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [show lam i = 0 from hall0 i (Finset.mem_univ i)]
        ring
      rw [hu0, hzero]
      simp
    · have hu_pos : 0 < u := lt_of_le_of_ne hu_nonneg (Ne.symm hu0)
      have hC : (u * t)^2 ≤ u * SB2 := by
        simpa [hmass_lam, hsumB] using hCB
      have hmul : u * (u * t^2) ≤ u * SB2 := by nlinarith [hC]
      exact le_of_mul_le_mul_left hmul hu_pos
  have hsum_expand :
      ∑ i, w i * ((a i - b i) * P i) =
        u * ((x+y)*(x^2+y^2)) +
        (3*x^2+2*x*y+y^2)*(u*s) +
        (x^2+2*x*y+3*y^2)*(u*t) +
        4/3*(x*SA2 + y*SB2) := by
    have hcongr : ∑ i, w i * ((a i - b i) * P i) =
        ∑ i, ((x+y)*(x^2+y^2) * lam i +
          (3*x^2+2*x*y+y^2)*(lam i*(a i-x)) +
          (x^2+2*x*y+3*y^2)*(lam i*(b i-y)) +
          (4/3*x)*(lam i*(a i-x)^2) +
          (4/3*y)*(lam i*(b i-y)^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [P, lam]
      ring
    rw [hcongr]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hmass_lam, hsumA, hsumB]
    simp only [SA2, SB2]
    ring
  have hquad : 4/3*(x*(u*s^2) + y*(u*t^2)) ≤ 4/3*(x*SA2 + y*SB2) := by
    have hxSA : x * (u*s^2) ≤ x * SA2 := mul_le_mul_of_nonneg_left hSA hx0
    have hySB : y * (u*t^2) ≤ y * SB2 := mul_le_mul_of_nonneg_left hSB hy
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4/3)
    linarith
  have htarget_le_expand :
      u * ((x+y)*(x^2+y^2) + (3*x^2+2*x*y+y^2)*s +
        (x^2+2*x*y+3*y^2)*t + 4/3*(x*s^2+y*t^2))
      ≤ ∑ i, w i * ((a i - b i) * P i) := by
    rw [hsum_expand]
    have hEq : u * ((x+y)*(x^2+y^2) + (3*x^2+2*x*y+y^2)*s +
        (x^2+2*x*y+3*y^2)*t + 4/3*(x*s^2+y*t^2))
        = u * ((x+y)*(x^2+y^2)) +
          (3*x^2+2*x*y+y^2)*(u*s) +
          (x^2+2*x*y+3*y^2)*(u*t) +
          4/3*(x*(u*s^2) + y*(u*t^2)) := by ring
    rw [hEq]
    linarith [hquad]
  exact le_trans htarget_le_expand hsum_point
