import AFTD.Prelude

/-!
# hypermetric_axis_two_levels

Topic: combinatorics   Node: 9f447935f81b

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Helper for the axial route to hypermetric_stationary_coordinates and the test of the inverse sign condition.

Let a,t,p,w,C be finite real arrays with all 1−aᵢtⱼ positive and ∑ₗ (pᵢ+tₗwᵢ)Cⱼₗ=1/(1−aᵢtⱼ). If t takes three pairwise distinct values and aᵢ≠aₖ, every aₕ equals aᵢ or aₖ.
-/

lemma hypermetric_axis_two_levels_cauchy2 (x11 x22 x12 x21 : ℝ)
    (h11 : x11 ≠ 0) (h22 : x22 ≠ 0) (h12 : x12 ≠ 0) (h21 : x21 ≠ 0) :
    (1 / x11 * (1 / x22) - 1 / x12 * (1 / x21)) * (x11 * x22 * x12 * x21) =
    x12 * x21 - x11 * x22 := by
  have h1 : 1 / x11 * (1 / x22) * (x11 * x22 * x12 * x21) = x12 * x21 := by
    calc 1 / x11 * (1 / x22) * (x11 * x22 * x12 * x21)
      _ = (1 / x11 * x11) * (1 / x22 * x22) * (x12 * x21) := by ring
      _ = 1 * 1 * (x12 * x21) := by rw [one_div_mul_cancel h11, one_div_mul_cancel h22]
      _ = x12 * x21 := by ring
  have h2 : 1 / x12 * (1 / x21) * (x11 * x22 * x12 * x21) = x11 * x22 := by
    calc 1 / x12 * (1 / x21) * (x11 * x22 * x12 * x21)
      _ = (1 / x12 * x12) * (1 / x21 * x21) * (x11 * x22) := by ring
      _ = 1 * 1 * (x11 * x22) := by rw [one_div_mul_cancel h12, one_div_mul_cancel h21]
      _ = x11 * x22 := by ring
  linarith

lemma hypermetric_axis_two_levels_poly_identity (ai ak ah tr ts tv : ℝ) :
    (ai - ak) * (ah - ai) * (ah - ak) * (tr - ts) * (tr - tv) * (ts - tv) =
      (ai - ak) * (tr - ts) * (ai - ah) * (tr - tv) * ((1 - ak * tv) * (1 - ah * ts)) -
      (ai - ak) * (tr - tv) * (ai - ah) * (tr - ts) * ((1 - ak * ts) * (1 - ah * tv)) := by
  ring

open Finset in
theorem hypermetric_axis_two_levels {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ) (t : J → ℝ) (p w : I → ℝ) (C : J → J → ℝ)
    (hx : ∀ i j, 0 < 1-a i*t j)
    (dual : ∀ i j, ∑ l, (p i+t l*w i)*C j l = 1/(1-a i*t j))
    (r s v : J) (rs : t r ≠ t s) (rv : t r ≠ t v) (sv : t s ≠ t v)
    (i k : I) (ne : a i ≠ a k) :
    ∀ h, a h = a i ∨ a h = a k := by
  let f : J → ℝ := fun j => ∑ l, C j l
  let g : J → ℝ := fun j => ∑ l, t l * C j l
  have hM : ∀ i j, 1 / (1 - a i * t j) = p i * f j + w i * g j := by
    intro i j
    dsimp [f, g]
    rw [← dual]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    ring
  let X : I → J → ℝ := fun i j => 1 - a i * t j
  let D : I → I → J → J → ℝ := fun i1 i2 j1 j2 =>
    (1 / X i1 j1) * (1 / X i2 j2) - (1 / X i1 j2) * (1 / X i2 j1)
  have hD_rank : ∀ i1 i2 j1 j2,
      D i1 i2 j1 j2 = (p i1 * w i2 - p i2 * w i1) * (f j1 * g j2 - f j2 * g j1) := by
    intro i1 i2 j1 j2
    dsimp [D, X]
    rw [hM i1 j1, hM i2 j2, hM i1 j2, hM i2 j1]
    ring
  have h_minor : ∀ i1 i2 j1 j2,
      D i1 i2 j1 j2 * (X i1 j1 * X i2 j2 * X i1 j2 * X i2 j1) =
      (a i1 - a i2) * (t j1 - t j2) := by
    intro i1 i2 j1 j2
    have := hypermetric_axis_two_levels_cauchy2 (X i1 j1) (X i2 j2) (X i1 j2) (X i2 j1)
      (hx i1 j1).ne' (hx i2 j2).ne' (hx i1 j2).ne' (hx i2 j1).ne'
    rw [this]
    dsimp [X]
    ring
  intro h
  have hD : D i k r s * D i h r v = D i k r v * D i h r s := by
    rw [hD_rank i k r s, hD_rank i h r v, hD_rank i k r v, hD_rank i h r s]
    ring
  have H_ik_rs := h_minor i k r s
  have H_ih_rv := h_minor i h r v
  have H_ik_rv := h_minor i k r v
  have H_ih_rs := h_minor i h r s
  have L : (a i - a k) * (t r - t s) * (a i - a h) * (t r - t v) * (X k v * X h s) =
      (D i k r s * D i h r v) *
      (X i r * X k s * X i s * X k r * (X i r * X h v * X i v * X h r) * (X k v * X h s)) := by
    calc (a i - a k) * (t r - t s) * (a i - a h) * (t r - t v) * (X k v * X h s)
      _ = ((a i - a k) * (t r - t s)) * ((a i - a h) * (t r - t v)) * (X k v * X h s) := by ring
      _ = (D i k r s * (X i r * X k s * X i s * X k r)) *
          (D i h r v * (X i r * X h v * X i v * X h r)) * (X k v * X h s) := by
        rw [H_ik_rs, H_ih_rv]
      _ = (D i k r s * D i h r v) *
          (X i r * X k s * X i s * X k r * (X i r * X h v * X i v * X h r) * (X k v * X h s)) := by ring
  have R : (a i - a k) * (t r - t v) * (a i - a h) * (t r - t s) * (X k s * X h v) =
      (D i k r v * D i h r s) *
      (X i r * X k v * X i v * X k r * (X i r * X h s * X i s * X h r) * (X k s * X h v)) := by
    calc (a i - a k) * (t r - t v) * (a i - a h) * (t r - t s) * (X k s * X h v)
      _ = ((a i - a k) * (t r - t v)) * ((a i - a h) * (t r - t s)) * (X k s * X h v) := by ring
      _ = (D i k r v * (X i r * X k v * X i v * X k r)) *
          (D i h r s * (X i r * X h s * X i s * X h r)) * (X k s * X h v) := by
        rw [H_ik_rv, H_ih_rs]
      _ = (D i k r v * D i h r s) *
          (X i r * X k v * X i v * X k r * (X i r * X h s * X i s * X h r) * (X k s * X h v)) := by ring
  have P : X i r * X k s * X i s * X k r * (X i r * X h v * X i v * X h r) * (X k v * X h s) =
           X i r * X k v * X i v * X k r * (X i r * X h s * X i s * X h r) * (X k s * X h v) := by ring
  have h_eq : (a i - a k) * (t r - t s) * (a i - a h) * (t r - t v) * (X k v * X h s) =
              (a i - a k) * (t r - t v) * (a i - a h) * (t r - t s) * (X k s * X h v) := by
    rw [L, R, hD, P]
  have h_diff : (a i - a k) * (a h - a i) * (a h - a k) * (t r - t s) * (t r - t v) * (t s - t v) = 0 := by
    calc (a i - a k) * (a h - a i) * (a h - a k) * (t r - t s) * (t r - t v) * (t s - t v)
      _ = (a i - a k) * (t r - t s) * (a i - a h) * (t r - t v) * (X k v * X h s) -
          (a i - a k) * (t r - t v) * (a i - a h) * (t r - t s) * (X k s * X h v) := by
        exact hypermetric_axis_two_levels_poly_identity (a i) (a k) (a h) (t r) (t s) (t v)
      _ = 0 := by rw [h_eq, sub_self]
  have h1 : a i - a k ≠ 0 := sub_ne_zero.mpr ne
  have h2 : t r - t s ≠ 0 := sub_ne_zero.mpr rs
  have h3 : t r - t v ≠ 0 := sub_ne_zero.mpr rv
  have h4 : t s - t v ≠ 0 := sub_ne_zero.mpr sv
  simp only [mul_eq_zero, h1, h2, h3, h4, false_or, or_false] at h_diff
  rcases h_diff with h_diff | h_diff
  · left; exact sub_eq_zero.mp h_diff
  · right; exact sub_eq_zero.mp h_diff
