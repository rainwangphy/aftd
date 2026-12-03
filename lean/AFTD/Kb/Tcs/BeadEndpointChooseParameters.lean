import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# bead_endpoint_choose_parameters

Topic: graphs   Node: a14043cd537a

Provenance: helper lemma. Endpoint transfer for an antipodal cycle bead toward arXiv:2612.00029, Conjecture 1.

Convert natural endpoint and bead sizes into the exact integer triangular-number parameters and prove the floor-count lower bound.
-/

theorem bead_endpoint_choose_parameters (a k : ℕ) (ha : 2 ≤ a) (hk : 3 ≤ k) :
    let x : ℤ := (a * (a - 1) / 2 : ℕ)
    let xp : ℤ := ((a + k - 2) * (a + k - 2 - 1) / 2 : ℕ)
    let z : ℤ := (k * (k - 1) / 2 : ℕ)
    let t : ℤ := (k - 2 : ℕ)
    let T : ℤ := ((k - 2) * (k - 2 - 1) / 2 : ℕ)
    let q : ℤ := ((k - 1) * (k - 1) / 4 : ℕ)
    2*x = (a : ℤ)*((a : ℤ)-1) ∧
    xp = x + (a : ℤ)*t + T ∧ z = 1+2*t+T ∧
    2*T = t*(t-1) ∧ 1 ≤ t ∧ 0 ≤ T ∧ t ≤ q := by
  dsimp only
  have a1 : 1 ≤ a := by omega
  have k1 : 1 ≤ k := by omega
  have k2 : 2 ≤ k := by omega
  have ak1 : 1 ≤ a+k-2 := by omega
  have t1 : 1 ≤ k-2 := by omega
  have hxa := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self a)
  have hxp := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self (a+k-2))
  have hz := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self k)
  have hT := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self (k-2))
  have hxa' : 2*((a*(a-1)/2 : ℕ) : ℤ) = (a : ℤ)*((a : ℤ)-1) := by
    exact_mod_cast (show 2*(a*(a-1)/2) = a*(a-1) by omega)
  have hxp' : 2*(((a+k-2)*(a+k-2-1)/2 : ℕ) : ℤ) = ((a+k-2 : ℕ) : ℤ)*(((a+k-2 : ℕ) : ℤ)-1) := by
    exact_mod_cast (show 2*((a+k-2)*(a+k-2-1)/2) = (a+k-2)*(a+k-2-1) by omega)
  have hz' : 2*((k*(k-1)/2 : ℕ) : ℤ) = (k : ℤ)*((k : ℤ)-1) := by
    exact_mod_cast (show 2*(k*(k-1)/2) = k*(k-1) by omega)
  have hT' : 2*(((k-2)*(k-2-1)/2 : ℕ) : ℤ) = ((k-2 : ℕ) : ℤ)*(((k-2 : ℕ) : ℤ)-1) := by
    exact_mod_cast (show 2*((k-2)*(k-2-1)/2) = (k-2)*(k-2-1) by omega)
  have hsub : ((k-2 : ℕ) : ℤ) = (k : ℤ)-2 := by omega
  have hsum : ((a+k-2 : ℕ) : ℤ) = (a : ℤ)+(k : ℤ)-2 := by omega
  have hsq : 4*(k-2) ≤ (k-1)*(k-1) := by
    have zz : 0 ≤ ((k : ℤ)-3)^2 := sq_nonneg _
    have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
    have : (4 : ℤ)*((k : ℤ)-2) ≤ ((k : ℤ)-1)*((k : ℤ)-1) := by nlinarith
    have hs1 : ((k-1 : ℕ) : ℤ) = (k : ℤ)-1 := by omega
    have hi : (4 : ℤ)*((k-2 : ℕ) : ℤ) ≤ ((k-1 : ℕ) : ℤ)*((k-1 : ℕ) : ℤ) := by
      rw [hsub, hs1]; exact this
    exact_mod_cast hi
  have hqnat : k-2 ≤ (k-1)*(k-1)/4 := (Nat.le_div_iff_mul_le (by omega)).2 (by simpa [Nat.mul_comm] using hsq)
  have hq : ((k-2 : ℕ) : ℤ) ≤ (((k-1)*(k-1)/4 : ℕ) : ℤ) := by exact_mod_cast hqnat
  have ht : (1 : ℤ) ≤ ((k-2 : ℕ) : ℤ) := by exact_mod_cast t1
  have hT0 : (0 : ℤ) ≤ (((k-2)*(k-2-1)/2 : ℕ) : ℤ) := by positivity
  rw [hsum] at hxp'
  rw [hsub] at hT'
  constructor
  · exact hxa'
  constructor
  · nlinarith only [hxp', hxa', hT', hsub]
  constructor
  · nlinarith only [hz', hT', hsub]
  constructor
  · nlinarith only [hT', hsub]
  exact ⟨ht,hT0,hq⟩
