import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# prime_power_tiling_geometric_factor

Topic: elementary_number_theory   Node: 0d6b91a6b17b

Provenance: helper lemma. arXiv:2612.28014 Section 3.1

For natural numbers $p$, $e$, and $k$ with $p \ge 2$ and $k < e$, the geometric series with ratio $p^{p^k - p^e}$ sums to $(1 - p^{p^k - p^e})^{-1}$.
-/

/-- Each gap geometric factor in the prime-power Haar mass product sums to (1 - p^(p^k - p^e))⁻¹. -/
theorem prime_power_tiling_geometric_factor (p e k : ℕ) (hp : 2 ≤ p) (hk : k < e) :
    HasSum (fun g : ℕ => ((p : ℝ) ^ ((p ^ k : ℤ) - (p ^ e : ℤ))) ^ g)
      (1 - (p : ℝ) ^ ((p ^ k : ℤ) - (p ^ e : ℤ)))⁻¹ := by
  have hpow : p ^ k < p ^ e := Nat.pow_lt_pow_right (by omega) hk
  have hintpow_lt : (p : ℤ) ^ k < (p : ℤ) ^ e := by exact_mod_cast hpow
  have hpR_pos : (0 : ℝ) < p := by positivity
  have hpR_one : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hr_pos : 0 < (p : ℝ) ^ ((p ^ k : ℤ) - (p ^ e : ℤ)) :=
    zpow_pos hpR_pos _
  have hr_lt_one : (p : ℝ) ^ ((p ^ k : ℤ) - (p ^ e : ℤ)) < 1 := by
    let m : ℤ := (p : ℤ) ^ e - (p : ℤ) ^ k
    have hm : 0 < m := sub_pos.mpr hintpow_lt
    have hexp : (p ^ k : ℤ) - (p ^ e : ℤ) = -m := by
      dsimp [m]
      omega
    rw [hexp, zpow_neg]
    have hm_eq : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg (le_of_lt hm)).symm
    have hm_nat_pos : 0 < m.toNat := Int.lt_toNat.mpr hm
    rw [hm_eq, zpow_natCast]
    have hgt : (1 : ℝ) < (p : ℝ) ^ m.toNat :=
      one_lt_pow₀ hpR_one hm_nat_pos.ne'
    exact inv_lt_one_of_one_lt₀ hgt
  exact hasSum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt_one
