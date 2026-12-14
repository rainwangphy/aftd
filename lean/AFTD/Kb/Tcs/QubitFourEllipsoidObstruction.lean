import AFTD.Prelude

/-!
# qubit_four_ellipsoid_obstruction

Topic: quantum   Node: ce68057336c9

Provenance: helper lemma. Scalar contradiction after the two ellipsoid comparison and rotation in the dimension-four approach to OP-3544. See IN-1947.

Suppose p,q,g,s,r,d are real, p ≥ q ≥ 0, s ≥ 0, g ≥ 2s, p²+q² = 1+r, r ≤ 2, p²−q² = d ≤ r, d² ≤ 4sr, and 2g ≤ (p−q)². Then g = 0.
-/

theorem qubit_four_ellipsoid_obstruction (p q g s r d : ℝ)
    (hpq : q ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s) (hgs : 2 * s ≤ g)
    (henergy : p^2 + q^2 = 1 + r) (hr : r ≤ 2) (hd : p^2 - q^2 = d)
    (hdr : d ≤ r) (hrot : d^2 ≤ 4 * s * r)
    (hgap : 2 * g ≤ (p - q)^2) : g = 0 := by
  have hpadd : 0 ≤ p + q := by linarith
  have hd_nonneg : 0 ≤ d := by
    rw [← hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpq) hpadd]
  have hr0 : 0 ≤ r := le_trans hd_nonneg hdr
  have hg0 : 0 ≤ g := by linarith
  by_contra hg
  have hgpos : 0 < g := lt_of_le_of_ne hg0 (Ne.symm hg)
  have hsq : 0 < (p - q)^2 := by nlinarith
  have hpq' : q < p := by
    apply lt_of_le_of_ne hpq
    intro hqp
    apply sq_pos_iff.mp hsq
    linarith
  have hqpos : 0 < q := by
    have hq2 : 1 ≤ 2 * q^2 := by nlinarith
    nlinarith
  have hpq_gt : (1:ℝ)/2 < p * q := by
    have hmul : q * q < p * q := mul_lt_mul_of_pos_right hpq' hqpos
    have hq2 : 1 ≤ 2 * q^2 := by nlinarith
    nlinarith
  have hpqs : 2 < (p + q)^2 := by nlinarith
  have hdsq : d^2 = (p - q)^2 * (p + q)^2 := by
    rw [← hd]
    ring
  have hcontra1 : 4 * g < d^2 := by
    rw [hdsq]
    have hmul : (p - q)^2 * 2 < (p - q)^2 * (p + q)^2 :=
      mul_lt_mul_of_pos_left hpqs hsq
    nlinarith
  have h4sr : 4 * s * r ≤ 4 * g := by
    have h4s : 4 * s ≤ 2 * g := by linarith
    have h4sr1 : 4 * s * r ≤ (2 * g) * r :=
      mul_le_mul_of_nonneg_right h4s hr0
    have h2g : 0 ≤ 2 * g := by linarith
    have h2gr : (2 * g) * r ≤ (2 * g) * 2 :=
      mul_le_mul_of_nonneg_left hr h2g
    nlinarith
  have hd2le : d^2 ≤ 4 * g := le_trans hrot h4sr
  nlinarith
