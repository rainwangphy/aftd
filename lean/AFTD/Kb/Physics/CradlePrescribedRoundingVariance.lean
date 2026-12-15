import AFTD.Prelude

/-!
# cradle_prescribed_rounding_variance

Topic: classical_mechanics   Node: e622a586fff0

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For real u≥100, any real offset p and 2≤v≤8, some distribution on four displacements d with |d|≤6 and u+d in p plus twice an integer has squared-frequency increment (u+d)²−u² of mean zero and variance 4u²v.
-/

lemma cradle_prescribed_rounding_variance_two_point_prob (L R : ℝ) (hLR : L < R) (hL : L ≤ 0) (hR : 0 ≤ R) :
    let w0 := R / (R - L)
    let w1 := -L / (R - L)
    0 ≤ w0 ∧ 0 ≤ w1 ∧ w0 + w1 = 1 ∧ w0 * L + w1 * R = 0 ∧ w0 * L^2 + w1 * R^2 = -L * R := by
  intro w0 w1
  have hden : 0 < R - L := by linarith
  have hden_ne : R - L ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg hR (by linarith)
  · exact div_nonneg (by linarith) (by linarith)
  · dsimp [w0, w1]
    rw [← add_div]
    have : R + -L = R - L := by ring
    rw [this, div_self hden_ne]
  · dsimp [w0, w1]
    have : (R / (R - L)) * L + (-L / (R - L)) * R = (R * L - L * R) / (R - L) := by ring
    rw [this]
    ring
  · dsimp [w0, w1]
    have : (R / (R - L)) * L^2 + (-L / (R - L)) * R^2 = (-L * R * (R - L)) / (R - L) := by ring
    rw [this, mul_div_cancel_right₀ _ hden_ne]

lemma cradle_prescribed_rounding_variance_convex_combo (L1 R1 L2 R2 V1 V2 V : ℝ) (hV : V1 ≤ V) (hV2 : V ≤ V2) (hlt : V1 < V2)
    (w01 w11 w02 w12 : ℝ)
    (hw1 : 0 ≤ w01 ∧ 0 ≤ w11 ∧ w01 + w11 = 1)
    (hw2 : 0 ≤ w02 ∧ 0 ≤ w12 ∧ w02 + w12 = 1)
    (hmean1 : w01 * L1 + w11 * R1 = 0)
    (hmean2 : w02 * L2 + w12 * R2 = 0)
    (hvar1 : w01 * L1^2 + w11 * R1^2 = V1)
    (hvar2 : w02 * L2^2 + w12 * R2^2 = V2) :
    let lam := (V - V1) / (V2 - V1)
    let w : Fin 4 → ℝ := ![(1 - lam) * w01, (1 - lam) * w11, lam * w02, lam * w12]
    (∀ i, 0 ≤ w i) ∧
    (∑ i, w i) = 1 ∧
    (w 0 * L1 + w 1 * R1 + w 2 * L2 + w 3 * R2 = 0) ∧
    (w 0 * L1^2 + w 1 * R1^2 + w 2 * L2^2 + w 3 * R2^2 = V) := by
  intro lam w
  have hden : 0 < V2 - V1 := by linarith
  have hden_ne : V2 - V1 ≠ 0 := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hone_lam : 0 ≤ 1 - lam := by
    have : lam ≤ 1 := by
      dsimp [lam]
      rw [div_le_one hden]
      linarith
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 ≤ (1 - lam) * w01
      exact mul_nonneg hone_lam hw1.1
    · change 0 ≤ (1 - lam) * w11
      exact mul_nonneg hone_lam hw1.2.1
    · change 0 ≤ lam * w02
      exact mul_nonneg hlam0 hw2.1
    · change 0 ≤ lam * w12
      exact mul_nonneg hlam0 hw2.2.1
  · rw [Fin.sum_univ_four]
    change (1 - lam) * w01 + (1 - lam) * w11 + lam * w02 + lam * w12 = 1
    calc
      (1 - lam) * w01 + (1 - lam) * w11 + lam * w02 + lam * w12
      _ = (1 - lam) * (w01 + w11) + lam * (w02 + w12) := by ring
      _ = (1 - lam) * 1 + lam * 1 := by rw [hw1.2.2, hw2.2.2]
      _ = 1 := by ring
  · change (1 - lam) * w01 * L1 + (1 - lam) * w11 * R1 + lam * w02 * L2 + lam * w12 * R2 = 0
    calc
      (1 - lam) * w01 * L1 + (1 - lam) * w11 * R1 + lam * w02 * L2 + lam * w12 * R2
      _ = (1 - lam) * (w01 * L1 + w11 * R1) + lam * (w02 * L2 + w12 * R2) := by ring
      _ = (1 - lam) * 0 + lam * 0 := by rw [hmean1, hmean2]
      _ = 0 := by ring
  · change (1 - lam) * w01 * L1^2 + (1 - lam) * w11 * R1^2 + lam * w02 * L2^2 + lam * w12 * R2^2 = V
    calc
      (1 - lam) * w01 * L1^2 + (1 - lam) * w11 * R1^2 + lam * w02 * L2^2 + lam * w12 * R2^2
      _ = (1 - lam) * (w01 * L1^2 + w11 * R1^2) + lam * (w02 * L2^2 + w12 * R2^2) := by ring
      _ = (1 - lam) * V1 + lam * V2 := by rw [hvar1, hvar2]
      _ = V1 + lam * (V2 - V1) := by ring
      _ = V1 + ((V - V1) / (V2 - V1)) * (V2 - V1) := rfl
      _ = V1 + (V - V1) := by rw [div_mul_cancel₀ _ hden_ne]
      _ = V := by ring

lemma cradle_prescribed_rounding_variance_v1_le_8u2 (u a : ℝ) (hu : 100 ≤ u) (ha_lo : -2 ≤ a) (ha_hi : a ≤ 0) :
    let b := a + 2
    let L1 := (u + a)^2 - u^2
    let R1 := (u + b)^2 - u^2
    let V1 := -L1 * R1
    V1 ≤ 8 * u^2 := by
  intro b L1 R1 V1
  have h_id : 8 * u^2 - V1 = 4 * u * (u - 1) + (a + 1)^2 * ((2 * u + a + 1)^2 - 1) +
      (1 - (a + 1)) * (4 * u + 1 + (a + 1)) := by
    dsimp [V1, L1, R1, b]
    ring
  have h1 : 0 ≤ 4 * u * (u - 1) := by nlinarith
  have h2 : 0 ≤ (a + 1)^2 * ((2 * u + a + 1)^2 - 1) := by
    apply mul_nonneg (sq_nonneg _)
    have : 1 ≤ (2 * u + a + 1) := by linarith
    nlinarith
  have h3 : 0 ≤ (1 - (a + 1)) * (4 * u + 1 + (a + 1)) := by
    apply mul_nonneg <;> linarith
  linarith

lemma cradle_prescribed_rounding_variance_le_v2 (u a : ℝ) (hu : 100 ≤ u) (ha_lo : -2 ≤ a) (ha_hi : a ≤ 0) :
    let b := a + 2
    let L2 := (u + (a - 4))^2 - u^2
    let R2 := (u + (b + 4))^2 - u^2
    let V2 := -L2 * R2
    32 * u^2 ≤ V2 := by
  intro b L2 R2 V2
  let s := a + 1
  have hs_lo : -1 ≤ s := by linarith [ha_lo]
  have hs_hi : s ≤ 1 := by linarith [ha_hi]
  have h_id : V2 - 32 * u^2 = (1 - s^2) * ((2 * u + s)^2 - 25) +
      24 * (s + 1) * (4 * u + s - 1) +
      ((u - 100) * (64 * u + 6304) + 629824) := by
    dsimp [V2, L2, R2, b, s]
    ring
  have h1 : 0 ≤ (1 - s^2) * ((2 * u + s)^2 - 25) := by
    apply mul_nonneg
    · nlinarith
    · have : 5 ≤ 2 * u + s := by linarith
      nlinarith
  have h2 : 0 ≤ 24 * (s + 1) * (4 * u + s - 1) := by
    have : 0 ≤ (s + 1) := by linarith
    have : 0 ≤ (4 * u + s - 1) := by linarith
    positivity
  have h3 : 0 ≤ (u - 100) * (64 * u + 6304) + 629824 := by
    have : 0 ≤ u - 100 := by linarith
    have : 0 ≤ 64 * u + 6304 := by linarith
    positivity
  linarith

lemma cradle_prescribed_rounding_variance_signs_l_r (u a : ℝ) (hu : 100 ≤ u) (ha_lo : -2 < a) (ha_hi : a ≤ 0) :
    let b := a + 2
    let L1 := (u + a)^2 - u^2
    let R1 := (u + b)^2 - u^2
    let L2 := (u + (a - 4))^2 - u^2
    let R2 := (u + (b + 4))^2 - u^2
    (L1 ≤ 0 ∧ 0 ≤ R1 ∧ L1 < R1) ∧ (L2 ≤ 0 ∧ 0 ≤ R2 ∧ L2 < R2) := by
  intro b L1 R1 L2 R2
  have hL1_eq : L1 = a * (2 * u + a) := by dsimp [L1]; ring
  have hR1_eq : R1 = b * (2 * u + b) := by dsimp [R1]; ring
  have hL2_eq : L2 = (a - 4) * (2 * u + a - 4) := by dsimp [L2]; ring
  have hR2_eq : R2 = (b + 4) * (2 * u + b + 4) := by dsimp [R2]; ring
  have h2ua : 0 < 2 * u + a := by linarith
  have h2ub : 0 < 2 * u + b := by linarith
  have h2ua4 : 0 < 2 * u + a - 4 := by linarith
  have h2ub4 : 0 < 2 * u + b + 4 := by linarith
  have hb_pos : 0 < b := by linarith
  have ha4_neg : a - 4 < 0 := by linarith
  have hb4_pos : 0 < b + 4 := by linarith
  have hL1_nonpos : L1 ≤ 0 := by
    rw [hL1_eq]
    exact mul_nonpos_of_nonpos_of_nonneg ha_hi (by linarith)
  have hR1_pos : 0 < R1 := by
    rw [hR1_eq]
    exact mul_pos hb_pos h2ub
  have hL2_neg : L2 < 0 := by
    rw [hL2_eq]
    exact mul_neg_of_neg_of_pos ha4_neg h2ua4
  have hR2_pos : 0 < R2 := by
    rw [hR2_eq]
    exact mul_pos hb4_pos h2ub4
  refine ⟨⟨hL1_nonpos, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩

theorem cradle_prescribed_rounding_variance {u p v : ℝ} (hu : 100 ≤ u)
    (lo : 2 ≤ v) (hi : v ≤ 8) :
    ∃ (d w : Fin 4 → ℝ), (∀ i, |d i| ≤ 6 ∧ ∃ k : ℤ, u+d i=p+2*(k:ℝ)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i)=1 ∧
      (∑ i, w i*((u+d i)^2-u^2))=0 ∧
      (∑ i, w i*((u+d i)^2-u^2)^2)=4*u^2*v := by
  let t := (u - p) / 2
  let k0 : ℤ := ⌊t⌋
  let a := 2 * ((k0 : ℝ) - t)
  let b := a + 2
  let d : Fin 4 → ℝ := ![a, b, a - 4, b + 4]
  have ha_lo : -2 < a := by
    dsimp [a]
    have : t < (k0 : ℝ) + 1 := Int.lt_floor_add_one t
    linarith
  have ha_hi : a ≤ 0 := by
    dsimp [a]
    have : (k0 : ℝ) ≤ t := Int.floor_le t
    linarith
  have ha_lo_le : -2 ≤ a := by linarith
  have hd_prop : ∀ i : Fin 4, |d i| ≤ 6 ∧ ∃ k : ℤ, u + d i = p + 2 * (k : ℝ) := by
    intro i
    have h1 : (k0 : ℝ) ≤ t := Int.floor_le t
    have h2 : t < (k0 : ℝ) + 1 := Int.lt_floor_add_one t
    fin_cases i
    · refine ⟨?_, ⟨k0, ?_⟩⟩
      · change |a| ≤ 6; rw [abs_le]; constructor <;> linarith
      · change u + a = p + 2 * (k0 : ℝ); dsimp [a, t]; ring
    · refine ⟨?_, ⟨k0 + 1, ?_⟩⟩
      · change |b| ≤ 6; rw [abs_le]; constructor <;> linarith
      · change u + b = p + 2 * ((k0 + 1 : ℤ) : ℝ); dsimp [b, a, t]; push_cast; ring
    · refine ⟨?_, ⟨k0 - 2, ?_⟩⟩
      · change |(a - 4)| ≤ 6; rw [abs_le]; constructor <;> linarith
      · change u + (a - 4) = p + 2 * ((k0 - 2 : ℤ) : ℝ); dsimp [a, t]; push_cast; ring
    · refine ⟨?_, ⟨k0 + 3, ?_⟩⟩
      · change |(b + 4)| ≤ 6; rw [abs_le]; constructor <;> linarith
      · change u + (b + 4) = p + 2 * ((k0 + 3 : ℤ) : ℝ); dsimp [b, a, t]; push_cast; ring

  let L1 := (u + a)^2 - u^2
  let R1 := (u + b)^2 - u^2
  let L2 := (u + (a - 4))^2 - u^2
  let R2 := (u + (b + 4))^2 - u^2
  let V1 := -L1 * R1
  let V2 := -L2 * R2
  let V := 4 * u^2 * v

  have hsigns := cradle_prescribed_rounding_variance_signs_l_r u a hu ha_lo ha_hi
  have hV1_le := cradle_prescribed_rounding_variance_v1_le_8u2 u a hu ha_lo_le ha_hi
  have hle_V2 := cradle_prescribed_rounding_variance_le_v2 u a hu ha_lo_le ha_hi

  have hu2_pos : 0 < u^2 := by positivity
  have h8u2_le_V : 8 * u^2 ≤ V := by
    dsimp [V]
    nlinarith
  have hV_le_32u2 : V ≤ 32 * u^2 := by
    dsimp [V]
    nlinarith
  have hV1_le_V : V1 ≤ V := by linarith
  have hV_le_V2 : V ≤ V2 := by linarith
  have h8_lt_32 : 8 * u^2 < 32 * u^2 := by linarith
  have hV1_lt_V2 : V1 < V2 := by linarith

  have hprob1 := cradle_prescribed_rounding_variance_two_point_prob L1 R1 hsigns.1.2.2 hsigns.1.1 hsigns.1.2.1
  have hprob2 := cradle_prescribed_rounding_variance_two_point_prob L2 R2 hsigns.2.2.2 hsigns.2.1 hsigns.2.2.1

  let w01 := R1 / (R1 - L1)
  let w11 := -L1 / (R1 - L1)
  let w02 := R2 / (R2 - L2)
  let w12 := -L2 / (R2 - L2)

  let lam := (V - V1) / (V2 - V1)
  let w : Fin 4 → ℝ := ![(1 - lam) * w01, (1 - lam) * w11, lam * w02, lam * w12]

  have hcombo := cradle_prescribed_rounding_variance_convex_combo L1 R1 L2 R2 V1 V2 V hV1_le_V hV_le_V2 hV1_lt_V2
    w01 w11 w02 w12
    ⟨hprob1.1, hprob1.2.1, hprob1.2.2.1⟩
    ⟨hprob2.1, hprob2.2.1, hprob2.2.2.1⟩
    hprob1.2.2.2.1 hprob2.2.2.2.1
    hprob1.2.2.2.2 hprob2.2.2.2.2

  refine ⟨d, w, hd_prop, hcombo.1, hcombo.2.1, ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    change w 0 * L1 + w 1 * R1 + w 2 * L2 + w 3 * R2 = 0
    exact hcombo.2.2.1
  · rw [Fin.sum_univ_four]
    change w 0 * L1^2 + w 1 * R1^2 + w 2 * L2^2 + w 3 * R2^2 = 4 * u^2 * v
    exact hcombo.2.2.2
