import AFTD.Prelude
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData

/-!
# lu_split_linear_parameter

Topic: graphs   Node: 075ae85df3de

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Simultaneously imposing local data on both fractions of lu_bridge_completion_test.

For each n and each finite field with five or more elements some K≠0 gives two distinct roots modulo X−1. Choose z outside the at most three excluded values 0,1,1/2. Put K=z(1−z) and use the constant polynomials z and 1−z as witnesses via Polynomial.dvd_iff_isRoot. In characteristic two, z=1−z is impossible.
-/

open Polynomial LUCount LUPoly LUCover in
theorem lu_split_linear_parameter {F : Type} [Field F] [Fintype F] (hq : 5 ≤ Nat.card F)
    (n : ℕ) :
    ∃ K : F, K ≠ 0 ∧ (splitPrimes n K 1).Nonempty := by
  classical
  obtain ⟨z, hz0, hz1, hzinv⟩ : ∃ z : F, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ (2:F)⁻¹ := by
    have hcard : ({0, 1, (2:F)⁻¹} : Finset F).card < (Finset.univ : Finset F).card := by
      refine lt_of_le_of_lt (Finset.card_le_three) ?_
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      omega
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact ⟨z, hz.1, hz.2.1, hz.2.2⟩
  refine ⟨z * (1 - z), ?_, ?_⟩
  · exact mul_ne_zero hz0 (sub_ne_zero.mpr (Ne.symm hz1))
  · let K : F := z * (1 - z)
    let D : Polynomial F := Polynomial.X - Polynomial.C 1
    have mem_small_of_degree_lt : ∀ {m : ℕ} {p : Polynomial F},
        p.degree < (m : WithBot ℕ) → p ∈ LUCount.small F m := by
      intro m p hp
      unfold LUCount.small
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨p, by simpa [Polynomial.mem_degreeLT] using hp⟩, rfl⟩
    have hD_mem_primes : D ∈ LUCount.primes F 1 := by
      simp only [LUCount.primes, Finset.mem_filter]
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply mem_small_of_degree_lt
        have hdeg : D.degree < (2 : WithBot ℕ) := by
          dsimp only [D]
          rw [Polynomial.degree_X_sub_C]
          norm_num
        simpa using hdeg
      · exact Polynomial.monic_X_sub_C 1
      · exact Polynomial.irreducible_X_sub_C 1
      · exact Polynomial.natDegree_X_sub_C 1
    have hz_comp : z ≠ 1 - z := by
      intro h
      have hzz : z + z = 1 := by
        nth_rewrite 1 [h]
        ring
      have h2z : (2:F) * z = 1 := by
        calc (2:F) * z = z + z := by ring
          _ = 1 := hzz
      exact hzinv (eq_inv_of_mul_eq_one_right h2z)
    have hP1_mem : Polynomial.C z ∈ LUPoly.solutions n K D := by
      simp only [LUPoly.solutions, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [show D.natDegree = 1 from Polynomial.natDegree_X_sub_C 1]
        exact mem_small_of_degree_lt
          (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num))
      · rw [Polynomial.dvd_iff_isRoot]
        simp only [Polynomial.IsRoot, LUCount.H, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow, K]
        ring
    have hP2_mem : Polynomial.C (1 - z) ∈ LUPoly.solutions n K D := by
      simp only [LUPoly.solutions, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [show D.natDegree = 1 from Polynomial.natDegree_X_sub_C 1]
        exact mem_small_of_degree_lt
          (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num))
      · rw [Polynomial.dvd_iff_isRoot]
        simp only [Polynomial.IsRoot, LUCount.H, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow, K]
        ring
    have hPne : Polynomial.C z ≠ Polynomial.C (1 - z) := by
      intro h
      exact hz_comp (Polynomial.C_inj.mp h)
    have hcard_lt : 1 < (LUPoly.solutions n K D).card := by
      rw [Finset.one_lt_card]
      exact ⟨Polynomial.C z, hP1_mem, Polynomial.C (1 - z), hP2_mem, hPne⟩
    have hcard : 2 ≤ (LUPoly.solutions n K D).card := by omega
    refine ⟨D, ?_⟩
    simp only [splitPrimes, Finset.mem_filter]
    exact ⟨hD_mem_primes, hcard⟩
