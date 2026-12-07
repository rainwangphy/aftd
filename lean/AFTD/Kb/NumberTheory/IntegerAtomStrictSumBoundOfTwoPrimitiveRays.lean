import AFTD.Prelude
import AFTD.Kb.NumberTheory.TwoRayIntegerAtomCoeffSumLePrimitive
import AFTD.Kb.NumberTheory.TwoRayNonnegativeSumStrictBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# integer_atom_strict_sum_bound_of_two_primitive_rays

Topic: elementary_number_theory   Node: 00d2b9b09f38

Provenance: helper lemma.

An interior nonnegative lattice atom lying between two primitive rays has total weight strictly below B when one ray has weight below B and the other has weight at most B.
-/

theorem integer_atom_strict_sum_bound_of_two_primitive_rays {ι : Type*} [Fintype ι]
    (M : AddSubgroup (ι → ℤ)) (u v x : ι → ℤ)
    (huM : u ∈ M) (hvM : v ∈ M) (hxM : x ∈ M)
    (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ i, 0 ≤ v i) (hu : u ≠ 0) (hv : v ≠ 0)
    (hxu : x ≠ u) (hxv : x ≠ v)
    (hmin : ∀ y ∈ M, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ x i) → y = 0 ∨ y = x)
    (hprimu : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ u i) → d ∣ 1)
    (hprimv : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ v i) → d ∣ 1)
    (D a b : ℕ) (hD : 0 < D) (ha : 0 < a)
    (hrel : ∀ i, (D : ℤ) * x i = (a : ℤ) * u i + (b : ℤ) * v i)
    (B : ℤ) (hB : 0 ≤ B) (hub : (∑ i, u i) < B) (hvb : (∑ i, v i) ≤ B) :
    (∑ i, x i) < B := by
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD
  have hal : a < D := by
    by_contra! h
    have hx : ∀ i, u i ≤ x i := by
      intro i
      have hai : (D : ℤ) ≤ a := by exact_mod_cast h
      have hh := mul_le_mul_of_nonneg_right hai (hu0 i)
      have hbv : 0 ≤ (b : ℤ) * v i := mul_nonneg (Nat.cast_nonneg _) (hv0 i)
      have hr := hrel i
      nlinarith
    exact hxu ((hmin u huM hu0 hx).resolve_left hu).symm
  have hbl : b < D := by
    by_contra! h
    have hx : ∀ i, v i ≤ x i := by
      intro i
      have hbi : (D : ℤ) ≤ b := by exact_mod_cast h
      have hh := mul_le_mul_of_nonneg_right hbi (hv0 i)
      have hau : 0 ≤ (a : ℤ) * u i := mul_nonneg (Nat.cast_nonneg _) (hu0 i)
      have hr := hrel i
      nlinarith
    exact hxv ((hmin v hvM hv0 hx).resolve_left hv).symm
  have hc := two_ray_integer_atom_coeff_sum_le_primitive M u v x huM hvM hxM hu0 hv0 hu
    hmin hprimu hprimv D a b hD hal hbl hrel
  exact two_ray_nonnegative_sum_strict_bound u v x D a b hD ha hc B hB hub hvb hrel
