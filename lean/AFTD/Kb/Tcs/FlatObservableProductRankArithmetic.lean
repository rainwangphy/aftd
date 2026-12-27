import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableProductDenominator
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# flat_observable_product_rank_arithmetic

Topic: quantum   Node: 0add55aa87fa

Provenance: helper lemma. OP-4066. Under the proved additive gap estimate, this is the arithmetic obstruction to the projected product matrix being a scaled projection at positive deficit. Experiment 84783.

For integers k≥1024 and g>0 with g²≤4k, set R=k²+1, m=(k−1)R−g and L=(k−1)R²−(2k+1)gR+g². Then L does not divide k²mR².
-/

theorem flat_observable_product_rank_arithmetic {k g m R L : ℕ}
    (hk : 1024 ≤ k) (hR : R=k^2+1) (hg : 0 < g) (hg2 : g^2 ≤ 4*k)
    (hm : m+g=(k-1)*R) (he : L+(2*k+1)*g*R=(k-1)*R^2+g^2) :
    ¬ L ∣ (k^2*m)*R^2 := by
  intro h_dvd
  have hRpos : 0 < R := by rw [hR]; omega
  have hd : L ∣ (k^2 * m) * g^2 := flat_observable_product_denominator hRpos he h_dvd

  have h_id : k^2 * m + k^2 * g + (k - 1) * R = (k - 1) * R^2 := by
    have : k^2 * m + k^2 * g = k^2 * (m + g) := by ring
    rw [this, hm]
    have h1 : k^2 * ((k - 1) * R) + (k - 1) * R = (k^2 + 1) * ((k - 1) * R) := by ring
    rw [h1, ← hR]
    ring

  have h_sum : L + (2 * k + 1) * g * R = k^2 * m + (k^2 * g + (k - 1) * R + g^2) := by
    rw [he, ← h_id]
    ring

  have h_lt : k^2 * g + (k - 1) * R + g^2 < (2 * k + 1) * g * R := by
    have hk1 : k^2 < R := by rw [hR]; omega
    have hkg : k^2 * g < g * R := by
      calc k^2 * g < R * g := Nat.mul_lt_mul_of_pos_right hk1 hg
      _ = g * R := by ring
    have h1 : (k - 1) * R < k * R := by
      have : k - 1 < k := by omega
      exact Nat.mul_lt_mul_of_pos_right this hRpos
    have h2 : g^2 < R := by
      have : 4 * k < k^2 := by
        calc 4 * k < 1024 * k := by nlinarith
        _ ≤ k * k := Nat.mul_le_mul_right k hk
        _ = k^2 := by ring
      rw [hR]
      omega
    have h3 : (k - 1) * R + g^2 < 2 * k * g * R := by
      calc (k - 1) * R + g^2 < k * R + R := by omega
      _ = (k + 1) * R := by ring
      _ ≤ (2 * k) * R := by
        have : k + 1 ≤ 2 * k := by omega
        exact Nat.mul_le_mul_right R this
      _ = 2 * k * 1 * R := by ring
      _ ≤ 2 * k * g * R := by
        gcongr
        omega
    calc k^2 * g + (k - 1) * R + g^2 = (k^2 * g) + ((k - 1) * R + g^2) := by ring
    _ < g * R + 2 * k * g * R := by omega
    _ = (2 * k + 1) * g * R := by ring

  set u := (2 * k + 1) * g * R - (k^2 * g + (k - 1) * R + g^2) with hu_def
  have hu_pos : 0 < u := by
    dsimp [u]
    omega
  have hkm : k^2 * m = L + u := by
    dsimp [u]
    omega
  have hu_le : u ≤ (2 * k + 1) * g * R := by
    dsimp [u]
    omega

  have hd_u : L ∣ u * g^2 := by
    have h1 : (k^2 * m) * g^2 = L * g^2 + u * g^2 := by
      calc (k^2 * m) * g^2 = (L + u) * g^2 := by rw [hkm]
      _ = L * g^2 + u * g^2 := by ring
    rw [h1] at hd
    have h2 : L ∣ L * g^2 := dvd_mul_right L (g^2)
    exact (Nat.dvd_add_right h2).mp hd

  have hg16 : 16 * g ≤ k := by
    have h1 : (16 * g)^2 ≤ k^2 := by
      calc (16 * g)^2 = 256 * g^2 := by ring
      _ ≤ 256 * (4 * k) := by gcongr
      _ = 1024 * k := by ring
      _ ≤ k * k := Nat.mul_le_mul_right k hk
      _ = k^2 := by ring
    nlinarith

  have h_bound : 4 * k * (2 * k + 1) * g * R < (k - 2) * R^2 := by
    have h_split : (k - 2) * (k^2 + 1) + 2 * (k^2 + 1) = k * (k^2 + 1) := by
      rw [← Nat.add_mul]
      have : k - 2 + 2 = k := by omega
      rw [this]
    have h_mult : 16 * ((k - 2) * (k^2 + 1)) + 32 * (k^2 + 1) = 16 * (k * (k^2 + 1)) := by
      calc 16 * ((k - 2) * (k^2 + 1)) + 32 * (k^2 + 1)
        _ = 16 * ((k - 2) * (k^2 + 1) + 2 * (k^2 + 1)) := by ring
        _ = 16 * (k * (k^2 + 1)) := by rw [h_split]
    have h_bound_k : 4 * k * (2 * k + 1) * k + 32 * (k^2 + 1) < 16 * (k * (k^2 + 1)) := by
      have h_lhs : 4 * k * (2 * k + 1) * k + 32 * (k^2 + 1) = 8 * k^3 + 36 * k^2 + 32 := by ring
      have h_rhs : 16 * (k * (k^2 + 1)) = 16 * k^3 + 16 * k := by ring
      rw [h_lhs, h_rhs]
      have h_cube : 36 * k^2 + 32 < 8 * k^3 := by
        calc 36 * k^2 + 32 < 36 * k^2 + 32 * k^2 := by nlinarith
        _ = 68 * k^2 := by ring
        _ ≤ 8 * 1024 * k^2 := by omega
        _ ≤ 8 * k * k^2 := by
          have : 8 * 1024 ≤ 8 * k := by omega
          exact Nat.mul_le_mul_right (k^2) this
        _ = 8 * k^3 := by ring
      omega
    have h_k_lt : 4 * k * (2 * k + 1) * k < 16 * ((k - 2) * (k^2 + 1)) := by omega
    have h16 : 16 * (4 * k * (2 * k + 1) * g) < 16 * ((k - 2) * R) := by
      rw [hR]
      calc 16 * (4 * k * (2 * k + 1) * g) = 4 * k * (2 * k + 1) * (16 * g) := by ring
      _ ≤ 4 * k * (2 * k + 1) * k := Nat.mul_le_mul_left _ hg16
      _ < 16 * ((k - 2) * (k^2 + 1)) := h_k_lt
    have h_lin : 4 * k * (2 * k + 1) * g < (k - 2) * R := Nat.lt_of_mul_lt_mul_left h16
    calc 4 * k * (2 * k + 1) * g * R = (4 * k * (2 * k + 1) * g) * R := by ring
    _ < ((k - 2) * R) * R := Nat.mul_lt_mul_of_pos_right h_lin hRpos
    _ = (k - 2) * R^2 := by ring

  have h_k2 : (k - 2) * R^2 ≤ L := by
    have h_16 : 16 * ((2 * k + 1) * g) ≤ 16 * R := by
      rw [hR]
      calc 16 * ((2 * k + 1) * g) = (2 * k + 1) * (16 * g) := by ring
      _ ≤ (2 * k + 1) * k := Nat.mul_le_mul_left _ hg16
      _ = 2 * k^2 + k := by ring
      _ ≤ 16 * (k^2 + 1) := by
        have : k ≤ 14 * k^2 + 16 := by nlinarith
        omega
    have h_lin : (2 * k + 1) * g ≤ R := Nat.le_of_mul_le_mul_left h_16 (by decide)
    have h_km : (k - 2) * R^2 + R^2 = (k - 1) * R^2 := by
      calc (k - 2) * R^2 + R^2 = (k - 2) * R^2 + 1 * R^2 := by ring
      _ = (k - 2 + 1) * R^2 := by rw [← Nat.add_mul]
      _ = (k - 1) * R^2 := by
        have : k - 2 + 1 = k - 1 := by omega
        rw [this]
    have h_add : (k - 2) * R^2 + (2 * k + 1) * g * R ≤ L + (2 * k + 1) * g * R := by
      rw [he]
      have : (2 * k + 1) * g * R ≤ R^2 := by
        calc (2 * k + 1) * g * R = ((2 * k + 1) * g) * R := by ring
        _ ≤ R * R := Nat.mul_le_mul_right R h_lin
        _ = R^2 := by ring
      calc (k - 2) * R^2 + (2 * k + 1) * g * R ≤ (k - 2) * R^2 + R^2 := by omega
      _ = (k - 1) * R^2 := h_km
      _ ≤ (k - 1) * R^2 + g^2 := by omega
    exact Nat.le_of_add_le_add_right h_add

  have hu_g2_lt : u * g^2 < L := by
    have hu_g2 : u * g^2 ≤ 4 * k * (2 * k + 1) * g * R := by
      calc u * g^2 = g^2 * u := by ring
      _ ≤ (4 * k) * ((2 * k + 1) * g * R) := Nat.mul_le_mul hg2 hu_le
      _ = 4 * k * (2 * k + 1) * g * R := by ring
    exact lt_of_le_of_lt hu_g2 (lt_of_lt_of_le h_bound h_k2)

  have h_ug2_pos : 0 < u * g^2 := by
    have : 0 < g^2 := by nlinarith
    exact Nat.mul_pos hu_pos this

  have h_le : L ≤ u * g^2 := Nat.le_of_dvd h_ug2_pos hd_u
  omega
