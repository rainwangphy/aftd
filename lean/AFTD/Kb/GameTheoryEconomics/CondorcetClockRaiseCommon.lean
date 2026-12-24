import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_raise_common

Topic: social_choice   Node: 0914cf6c9b99

Provenance: helper lemma. OP-4157, IN-2719. See state/campaigns/condorcet_four_tools/clock_echo_box.md.

The lower suffix estimate at four normalized survivals above .58 increases in the first input.
-/

lemma condorcet_clock_raise_common_Q_mono {a b : ℝ} (ha : ClockMean.L ≤ a) (hb : b ≤ 1) (ab : a ≤ b) :
    ClockMean.Q a 1 ≤ ClockMean.Q b 1 := by
  rcases eq_or_lt_of_le ab with rfl | hab
  · rfl
  · have h1 := (ClockMean.support ha hb (le_of_lt hab)).1
    have h2 := (ClockMean.support ha hb (le_of_lt hab)).2.1
    have hpos : 0 < b - a := sub_pos.mpr hab
    nlinarith

lemma condorcet_clock_raise_common_bound_xyz_i2 (x y z : ℝ) (hx : 58/100 ≤ x) (hy : 58/100 ≤ y) (hz : 58/100 ≤ z) :
    (58/100)^2 * (x + y + z - 2 * (58/100)) ≤ x * y * z := by
  have hid : x * y * z - (58/100)^2 * (x + y + z - 2 * (58/100)) =
    (x - 58/100) * (y - 58/100) * z + (58/100) * ((x - 58/100) + (y - 58/100)) * (z - 58/100) := by ring
  have h1 : 0 ≤ x - 58/100 := by linarith
  have h2 : 0 ≤ y - 58/100 := by linarith
  have h3 : 0 ≤ z - 58/100 := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hnonneg : 0 ≤ (x - 58/100) * (y - 58/100) * z + (58/100) * ((x - 58/100) + (y - 58/100)) * (z - 58/100) := by positivity
  linarith [hid]

lemma condorcet_clock_raise_common_bound_xyz_i1 (x y z : ℝ) (hx : 58/100 ≤ x ∧ x ≤ 1) (hy : 58/100 ≤ y ∧ y ≤ 1) (hz : 58/100 ≤ z ∧ z ≤ 1) :
    (58/100) * (x + y + z - 1 - 58/100) ≤ x * y * z := by
  have hid : (1 - (58/100 : ℝ)) * (x * y * z - (58/100) * (x + y + z - 1 - 58/100)) =
    (x - 58/100) * (y - 58/100) * (z - 58/100) + (58/100) * (1 - x) * (1 - y) * (1 - z) := by ring
  have h1 : 0 ≤ x - 58/100 := by linarith [hx.1]
  have h2 : 0 ≤ y - 58/100 := by linarith [hy.1]
  have h3 : 0 ≤ z - 58/100 := by linarith [hz.1]
  have u1 : 0 ≤ 1 - x := by linarith [hx.2]
  have u2 : 0 ≤ 1 - y := by linarith [hy.2]
  have u3 : 0 ≤ 1 - z := by linarith [hz.2]
  have hnonneg : 0 ≤ (x - 58/100) * (y - 58/100) * (z - 58/100) + (58/100) * (1 - x) * (1 - y) * (1 - z) := by positivity
  have hsub : 0 < 1 - (58/100 : ℝ) := by norm_num
  nlinarith

lemma condorcet_clock_raise_common_bound_xyz_i0 (x y z : ℝ) (hx : 58/100 ≤ x ∧ x ≤ 1) (hy : 58/100 ≤ y ∧ y ≤ 1) (hz : 58/100 ≤ z ∧ z ≤ 1) :
    x + y + z - 2 ≤ x * y * z := by
  have hid : x * y * z - (x + y + z - 2) = (1 - x) * (1 - y) + (1 - x * y) * (1 - z) := by ring
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have h2 : 0 ≤ 1 - y := by linarith [hy.2]
  have h3 : 0 ≤ 1 - z := by linarith [hz.2]
  have hxy : x * y ≤ 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have h4 : 0 ≤ 1 - x * y := by linarith
  have hnonneg : 0 ≤ (1 - x) * (1 - y) + (1 - x * y) * (1 - z) := by positivity
  linarith [hid]

lemma condorcet_clock_raise_common_Q_le_four_i0 (v : ℝ) (hvL : 58/100 ≤ v) (hv1 : v ≤ 1) :
    ClockMean.Q ((1 + (2 + v)) / 4) 1 ≤ 4 * v := by
  have hu : 0 ≤ (v - 58/100) / (21/50) := div_nonneg (by linarith [hvL]) (by norm_num)
  have hw : 0 ≤ (1 - v) / (21/50) := div_nonneg (by linarith [hv1]) (by norm_num)
  set u : ℝ := (v - 58/100) / (21/50)
  set w : ℝ := (1 - v) / (21/50)
  have hpos : 0 ≤
      4 * (58/100 * w + u) * (u + w) ^ 5 -
      (4 * (u + w - 21/50 * (w / 4)) ^ 3 * (u + w) ^ 3 -
        ((u + w - 21/50 * (w / 4)) * (u + w) + ((u + w - 21/50 * (w / 4)) * (u + w) - (4 * u + 3 * w) / 4 * (999 * (u + w) - 461 * (w / 4)) / 1000)) *
        (((u + w - 21/50 * (w / 4)) * (u + w)) ^ 2 +
         ((u + w - 21/50 * (w / 4)) * (u + w) - (4 * u + 3 * w) / 4 * (999 * (u + w) - 461 * (w / 4)) / 1000) ^ 2)) := by
    ring_nf; positivity
  have hid : 4 * (58/100 * w + u) * (u + w) ^ 5 -
      (4 * (u + w - 21/50 * (w / 4)) ^ 3 * (u + w) ^ 3 -
        ((u + w - 21/50 * (w / 4)) * (u + w) + ((u + w - 21/50 * (w / 4)) * (u + w) - (4 * u + 3 * w) / 4 * (999 * (u + w) - 461 * (w / 4)) / 1000)) *
        (((u + w - 21/50 * (w / 4)) * (u + w)) ^ 2 +
         ((u + w - 21/50 * (w / 4)) * (u + w) - (4 * u + 3 * w) / 4 * (999 * (u + w) - 461 * (w / 4)) / 1000) ^ 2)) =
      4 * v - ClockMean.Q ((1 + (2 + v)) / 4) 1 := by
    unfold ClockMean.Q ClockMean.C ClockMean.V ClockQuad.shape ClockQuad.H
    dsimp [u, w]
    ring
  linarith [hpos, hid]

lemma condorcet_clock_raise_common_Q_le_four_i1 (v : ℝ) (hvL : 58/100 ≤ v) (hv1 : v ≤ 1) :
    ClockMean.Q ((1 + (58/100 + 1 + v)) / 4) 1 ≤ 4 * (58/100) * v := by
  have hu : 0 ≤ (v - 58/100) / (21/50) := div_nonneg (by linarith [hvL]) (by norm_num)
  have hw : 0 ≤ (1 - v) / (21/50) := div_nonneg (by linarith [hv1]) (by norm_num)
  set u : ℝ := (v - 58/100) / (21/50)
  set w : ℝ := (1 - v) / (21/50)
  have hpos : 0 ≤
      4 * (58/100) * (58/100 * w + u) * (u + w) ^ 5 -
      (4 * (u + w - 21/50 * ((u + 2 * w) / 4)) ^ 3 * (u + w) ^ 3 -
        ((u + w - 21/50 * ((u + 2 * w) / 4)) * (u + w) + ((u + w - 21/50 * ((u + 2 * w) / 4)) * (u + w) - (3 * u + 2 * w) / 4 * (999 * (u + w) - 461 * ((u + 2 * w) / 4)) / 1000)) *
        (((u + w - 21/50 * ((u + 2 * w) / 4)) * (u + w)) ^ 2 +
         ((u + w - 21/50 * ((u + 2 * w) / 4)) * (u + w) - (3 * u + 2 * w) / 4 * (999 * (u + w) - 461 * ((u + 2 * w) / 4)) / 1000) ^ 2)) := by
    ring_nf; positivity
  have hid : 4 * (58/100) * (58/100 * w + u) * (u + w) ^ 5 -
      (4 * (u + w - 21/50 * ((u + 2 * w) / 4)) ^ 3 * (u + w) ^ 3 -
        ((u + w - 21/50 * ((u + 2 * w) / 4)) * (u + w) + ((u + w - 21/50 * ((u + 2 * w) / 4)) * (u + w) - (3 * u + 2 * w) / 4 * (999 * (u + w) - 461 * ((u + 2 * w) / 4)) / 1000)) *
        (((u + w - 21/50 * ((u + 2 * w) / 4)) * (u + w)) ^ 2 +
         ((u + w - 21/50 * ((u + 2 * w) / 4)) * (u + w) - (3 * u + 2 * w) / 4 * (999 * (u + w) - 461 * ((u + 2 * w) / 4)) / 1000) ^ 2)) =
      4 * (58/100) * v - ClockMean.Q ((1 + (58/100 + 1 + v)) / 4) 1 := by
    unfold ClockMean.Q ClockMean.C ClockMean.V ClockQuad.shape ClockQuad.H
    dsimp [u, w]
    ring
  linarith [hpos, hid]

lemma condorcet_clock_raise_common_Q_le_four_i2 (v : ℝ) (hvL : 58/100 ≤ v) (hv1 : v ≤ 1) :
    ClockMean.Q ((1 + (2 * (58/100) + v)) / 4) 1 ≤ 4 * (58/100)^2 * v := by
  have hu : 0 ≤ (v - 58/100) / (21/50) := div_nonneg (by linarith [hvL]) (by norm_num)
  have hw : 0 ≤ (1 - v) / (21/50) := div_nonneg (by linarith [hv1]) (by norm_num)
  set u : ℝ := (v - 58/100) / (21/50)
  set w : ℝ := (1 - v) / (21/50)
  have hpos : 0 ≤
      4 * (58/100)^2 * (58/100 * w + u) * (u + w) ^ 5 -
      (4 * (u + w - 21/50 * ((2 * u + 3 * w) / 4)) ^ 3 * (u + w) ^ 3 -
        ((u + w - 21/50 * ((2 * u + 3 * w) / 4)) * (u + w) + ((u + w - 21/50 * ((2 * u + 3 * w) / 4)) * (u + w) - (2 * u + 1 * w) / 4 * (999 * (u + w) - 461 * ((2 * u + 3 * w) / 4)) / 1000)) *
        (((u + w - 21/50 * ((2 * u + 3 * w) / 4)) * (u + w)) ^ 2 +
         ((u + w - 21/50 * ((2 * u + 3 * w) / 4)) * (u + w) - (2 * u + 1 * w) / 4 * (999 * (u + w) - 461 * ((2 * u + 3 * w) / 4)) / 1000) ^ 2)) := by
    ring_nf; positivity
  have hid : 4 * (58/100)^2 * (58/100 * w + u) * (u + w) ^ 5 -
      (4 * (u + w - 21/50 * ((2 * u + 3 * w) / 4)) ^ 3 * (u + w) ^ 3 -
        ((u + w - 21/50 * ((2 * u + 3 * w) / 4)) * (u + w) + ((u + w - 21/50 * ((2 * u + 3 * w) / 4)) * (u + w) - (2 * u + 1 * w) / 4 * (999 * (u + w) - 461 * ((2 * u + 3 * w) / 4)) / 1000)) *
        (((u + w - 21/50 * ((2 * u + 3 * w) / 4)) * (u + w)) ^ 2 +
         ((u + w - 21/50 * ((2 * u + 3 * w) / 4)) * (u + w) - (2 * u + 1 * w) / 4 * (999 * (u + w) - 461 * ((2 * u + 3 * w) / 4)) / 1000) ^ 2)) =
      4 * (58/100)^2 * v - ClockMean.Q ((1 + (2 * (58/100) + v)) / 4) 1 := by
    unfold ClockMean.Q ClockMean.C ClockMean.V ClockQuad.shape ClockQuad.H
    dsimp [u, w]
    ring
  linarith [hpos, hid]

theorem condorcet_clock_raise_common (x y z a b : ℝ)
    (hx : 58/100 ≤ x ∧ x ≤ 1) (hy : 58/100 ≤ y ∧ y ≤ 1)
    (hz : 58/100 ≤ z ∧ z ≤ 1) (ha : 58/100 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    a*x*y*z-ClockMean.R ((a+x+y+z)/4) 1 ≤
    b*x*y*z-ClockMean.R ((b+x+y+z)/4) 1 := by
  have hL : ClockMean.L = 58/100 := rfl
  have hQ_mean : ClockMean.Q ((1 + x + y + z) / 4) 1 ≤ 4 * (x * y * z) := by
    by_cases ht1 : x + y + z ≤ 1 + 2 * (58/100 : ℝ)
    · have hvL : 58/100 ≤ x + y + z - 2 * (58/100 : ℝ) := by linarith [hx.1, hy.1, hz.1]
      have hv1 : x + y + z - 2 * (58/100 : ℝ) ≤ 1 := by linarith
      have hQ_v := condorcet_clock_raise_common_Q_le_four_i2 (x + y + z - 2 * (58/100 : ℝ)) hvL hv1
      have hxyz := condorcet_clock_raise_common_bound_xyz_i2 x y z hx.1 hy.1 hz.1
      have heq : (1 + x + y + z) / 4 = (1 + (2 * (58/100 : ℝ) + (x + y + z - 2 * (58/100 : ℝ)))) / 4 := by ring
      rw [heq]
      linarith
    · by_cases ht2 : x + y + z ≤ 2 + (58/100 : ℝ)
      · have hvL : 58/100 ≤ x + y + z - 1 - (58/100 : ℝ) := by linarith
        have hv1 : x + y + z - 1 - (58/100 : ℝ) ≤ 1 := by linarith
        have hQ_v := condorcet_clock_raise_common_Q_le_four_i1 (x + y + z - 1 - (58/100 : ℝ)) hvL hv1
        have hxyz := condorcet_clock_raise_common_bound_xyz_i1 x y z hx hy hz
        have heq : (1 + x + y + z) / 4 = (1 + (58/100 + 1 + (x + y + z - 1 - (58/100 : ℝ)))) / 4 := by ring
        rw [heq]
        linarith
      · have hvL : 58/100 ≤ x + y + z - 2 := by linarith
        have hv1 : x + y + z - 2 ≤ 1 := by linarith [hx.2, hy.2, hz.2]
        have hQ_v := condorcet_clock_raise_common_Q_le_four_i0 (x + y + z - 2) hvL hv1
        have hxyz := condorcet_clock_raise_common_bound_xyz_i0 x y z hx hy hz
        have heq : (1 + x + y + z) / 4 = (1 + (2 + (x + y + z - 2))) / 4 := by ring
        rw [heq]
        linarith
  have hQ_b : ClockMean.Q ((b + x + y + z) / 4) 1 ≤ 4 * (x * y * z) := by
    have hLa : ClockMean.L ≤ (b + x + y + z) / 4 := by
      rw [hL]; linarith [hx.1, hy.1, hz.1, ha, hab]
    have h1 : (1 + x + y + z) / 4 ≤ 1 := by linarith [hx.2, hy.2, hz.2]
    have hle : (b + x + y + z) / 4 ≤ (1 + x + y + z) / 4 := by linarith [hb]
    have hmono := condorcet_clock_raise_common_Q_mono hLa h1 hle
    linarith [hmono, hQ_mean]
  have hLa' : ClockMean.L ≤ (a + x + y + z) / 4 := by
    rw [hL]; linarith [hx.1, hy.1, hz.1, ha]
  have hb'1 : (b + x + y + z) / 4 ≤ 1 := by linarith [hx.2, hy.2, hz.2, hb]
  have hab' : (a + x + y + z) / 4 ≤ (b + x + y + z) / 4 := by linarith [hab]
  have hsupp := (ClockMean.support hLa' hb'1 hab').2.1
  have hdiff : (a + x + y + z) / 4 - (b + x + y + z) / 4 = - ((b - a) / 4) := by ring
  rw [hdiff] at hsupp
  have hba : 0 ≤ b - a := by linarith
  nlinarith
