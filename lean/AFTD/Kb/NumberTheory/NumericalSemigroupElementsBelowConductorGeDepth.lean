import AFTD.Prelude
import AFTD.Kb.Tcs.NumericalSemigroupMultiplicity
import AFTD.Kb.Tcs.NumericalSemigroup
import AFTD.Kb.NumberTheory.NumericalSemigroupConductor
import AFTD.Kb.NumberTheory.NumericalSemigroupElementsBelowConductor

/-!
# numerical_semigroup_elements_below_conductor_ge_depth

Topic: elementary_number_theory   Node: c55b418c7168

Provenance: helper lemma. arXiv:2612.31370 Proposition 2.1

The number of elements of a numerical semigroup S strictly below its conductor c is at least the depth q = (c + m - 1) / m.
-/

/-- The number of elements of S strictly below the conductor is at least the depth ceil(c / m). -/
theorem numerical_semigroup_elements_below_conductor_ge_depth
    (S : NumericalSemigroup) :
    (numerical_semigroup_conductor S + numerical_semigroup_multiplicity S - 1) /
      numerical_semigroup_multiplicity S ≤
    numerical_semigroup_elements_below_conductor S := by
  let c := numerical_semigroup_conductor S
  let m := numerical_semigroup_multiplicity S
  let q := (c + m - 1) / m
  let T : Set ℕ := {x ∈ (S.toAddSubmonoid : Set ℕ) | 0 < x}
  have hT_nonempty : T.Nonempty := by
    rcases (Set.Finite.bddAbove S.finite_compl) with ⟨N, hN⟩
    refine ⟨N + 1, ?_, Nat.succ_pos N⟩
    by_contra hmem
    have hcompl : N + 1 ∈ ((S.toAddSubmonoid : Set ℕ)ᶜ) := by
      simpa using hmem
    have hle : N + 1 ≤ N := hN hcompl
    omega
  have hmT : m ∈ T := by
    change sInf T ∈ T
    exact Nat.sInf_mem hT_nonempty
  have hm_mem : m ∈ (S.toAddSubmonoid : Set ℕ) := hmT.1
  have hm_pos : 0 < m := hmT.2
  let f : ℕ → ℕ := fun i => i * m
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    exact Nat.eq_of_mul_eq_mul_right hm_pos hab
  have hsub : f '' (Set.Iio q) ⊆ (S.toAddSubmonoid : Set ℕ) ∩ Set.Iio c := by
    rintro x ⟨i, hi, rfl⟩
    dsimp [f]
    refine ⟨?_, ?_⟩
    · have hmem := AddSubmonoid.nsmul_mem S.toAddSubmonoid hm_mem i
      simpa [nsmul_eq_mul, mul_comm] using hmem
    · rw [Set.mem_Iio] at hi ⊢
      have h1 : i + 1 ≤ (c + m - 1) / m := hi
      rw [Nat.le_div_iff_mul_le hm_pos] at h1
      have h2 : (i + 1) * m = i * m + m := by ring
      omega
  have hfin : ((S.toAddSubmonoid : Set ℕ) ∩ Set.Iio c).Finite :=
    (Set.finite_Iio c).inter_of_right _
  have hcard := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_image_of_injective _ hf_inj] at hcard
  rw [Set.ncard_Iio_nat] at hcard
  exact hcard
