import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# primitive_proportional_integer_multiple

Topic: elementary_number_theory   Node: 94045dafb9e5

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (kernel coefficient interface)

Every nonnegative integer vector proportional to a primitive nonnegative integer vector is a nonnegative integer multiple of it.
-/

theorem primitive_proportional_integer_multiple
    {ι : Type*} (u y : ι → ℤ)
    (hu0 : ∀ i, 0 ≤ u i) (hun : u ≠ 0)
    (hy0 : ∀ i, 0 ≤ y i)
    (hprop : ∀ i j, u i * y j = u j * y i)
    (hprim : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ u i) → d ∣ 1) :
    ∃ k : ℕ, ∀ i, y i = (k : ℤ) * u i := by
  have ⟨j, hj⟩ : ∃ j, 0 < u j := by
    by_contra! h
    apply hun
    funext i
    have := hu0 i
    have := h i
    change u i = 0
    omega
  let D : ℕ := (u j).natAbs
  let b : ℕ := (y j).natAbs
  have hD : (D : ℤ) = u j := Int.natAbs_of_nonneg (by omega)
  have hb : (b : ℤ) = y j := Int.natAbs_of_nonneg (hy0 j)
  have hDpos : 0 < D := by omega
  let g : ℕ := D.gcd b
  let D' : ℕ := D / g
  let b' : ℕ := b / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b hDpos
  have hcop : Nat.Coprime D' b' := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b hDpos)
  have hrel : ∀ i, (D' : ℤ) * y i = (b' : ℤ) * u i := by
    intro i
    have he := hprop i j
    rw [← hD, ← hb] at he
    have he2 : ((D : ℤ) * y i) = ((b : ℤ) * u i) := by nlinarith
    have hDg : (D : ℤ) = (g : ℤ) * (D' : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left D b)).symm
    have hbg : (b : ℤ) = (g : ℤ) * (b' : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right D b)).symm
    rw [hDg, hbg] at he2
    have hgz : (g : ℤ) ≠ 0 := by omega
    nlinarith
  have hdvd : ∀ i, (D' : ℤ) ∣ u i := by
    intro i
    have h1 : (D' : ℤ) ∣ (b' : ℤ) * u i := by
      use y i
      rw [hrel i]
    have hgcd : Int.gcd (D' : ℤ) (b' : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hcop
    exact Int.dvd_of_dvd_mul_right_of_gcd_one h1 hgcd
  have hD'1 : D' = 1 := Nat.dvd_one.mp (hprim D' hdvd)
  refine ⟨b', ?_⟩
  intro i
  have h := hrel i
  rw [hD'1, Nat.cast_one, one_mul] at h
  exact h
