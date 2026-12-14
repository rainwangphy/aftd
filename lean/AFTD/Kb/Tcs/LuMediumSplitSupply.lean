import AFTD.Prelude
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuMonicMeanRecursion

/-!
# lu_medium_split_supply

Topic: graphs   Node: 1de3f18c3aec

Provenance: helper lemma. Helper for the OP-3475 campaign, arXiv:2612.15984, Conjecture 1. Harmonic sum of split factors from lu_split_prime_supply.

Over a finite field of odd characteristic and for nonzero K, combine all monic primes having at least two roots of H(n,K) in degrees from a through z inclusive. For a≥2, z≤n and q^floor(a/2)≥100n they have exactly two roots and norm at least 100n. The sum of twice the inverse norm over them is at least half the harmonic sum over those degrees.
-/

open Polynomial Finset LUCount LUPoly LUCover Classical in
theorem lu_medium_split_supply {F : Type} [Field F] [Fintype F] {K : F} {n a z : ℕ}
    (h2 : (2:F) ≠ 0) (hk : K ≠ 0) (ha : 2 ≤ a) (hz : z ≤ n)
    (hs : 100*n ≤ Nat.card F^(a/2)) :
    let S := (Icc a z).biUnion (splitPrimes n K)
    (∀ p ∈ S, p.Monic ∧ Irreducible p ∧ (solutions n K p).card = 2 ∧
      a ≤ p.natDegree ∧ p.natDegree ≤ z ∧ 100*n ≤ Nat.card F^p.natDegree) ∧
      ∑ j ∈ Icc a z, 1/(2*(j:ℝ)) ≤ ∑ p ∈ S, 2/(Nat.card F:ℝ)^p.natDegree := by
  intro S
  have hq2 : 2 ≤ Nat.card F := by
    have := q2 F
    exact_mod_cast this
  have hq1 : 1 ≤ Nat.card F := by omega
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [mem_biUnion] at hp
    rcases hp with ⟨j, hj, hpj⟩
    rw [mem_Icc] at hj
    rw [splitPrimes, mem_filter, mem_primes] at hpj
    rcases hpj with ⟨⟨hmon, hirr, hdeg⟩, hcard⟩
    have hsol_le : (solutions n K p).card ≤ 2 := by
      have h := @rho_bound F _ _ n p K 1 1 ⟨hmon, hirr⟩ hk (by omega) (by omega) (Or.inl (by omega))
      simp only [pow_one, tsub_self, pow_zero, mul_one] at h
      change (↑(solutions n K p).card : ℝ) ≤ 2 at h
      exact_mod_cast h
    have hsol_eq : (solutions n K p).card = 2 := by omega
    have hdeg_a : a ≤ p.natDegree := by omega
    have hdeg_z : p.natDegree ≤ z := by omega
    have hcard_pow : 100 * n ≤ Nat.card F ^ p.natDegree := by
      have : a / 2 ≤ p.natDegree := by omega
      have hle : Nat.card F ^ (a / 2) ≤ Nat.card F ^ p.natDegree :=
        Nat.pow_le_pow_right hq1 this
      omega
    exact ⟨hmon, hirr, hsol_eq, hdeg_a, hdeg_z, hcard_pow⟩
  · have h_disj : (↑(Icc a z) : Set ℕ).PairwiseDisjoint (splitPrimes n K) := by
      intro j1 _ j2 _ hne
      change Disjoint (splitPrimes n K j1) (splitPrimes n K j2)
      rw [Finset.disjoint_left]
      intro p hp hq
      rw [splitPrimes, mem_filter, mem_primes] at hp hq
      have : j1 = j2 := by rw [←hp.1.2.2, hq.1.2.2]
      exact hne this
    have h_sum : ∑ p ∈ S, (2 : ℝ) / (Nat.card F : ℝ) ^ p.natDegree =
        ∑ j ∈ Icc a z, ((splitPrimes n K j).card : ℝ) * (2 / (Nat.card F : ℝ) ^ j) := by
      change ∑ p ∈ (Icc a z).biUnion (splitPrimes n K), (2 : ℝ) / (Nat.card F : ℝ) ^ p.natDegree = _
      rw [Finset.sum_biUnion h_disj]
      apply Finset.sum_congr rfl
      intro j _
      have h (p : F[X]) (hp : p ∈ splitPrimes n K j) :
          (2 : ℝ) / (Nat.card F : ℝ) ^ p.natDegree = 2 / (Nat.card F : ℝ) ^ j := by
        rw [splitPrimes, mem_filter, mem_primes] at hp
        rw [hp.1.2.2]
      rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
    rw [h_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [mem_Icc] at hj
    have hj2 : 2 ≤ j := by omega
    have hjn : j ≤ n := by omega
    have hsj : 100 * n ≤ Nat.card F ^ (j / 2) := by
      have : a / 2 ≤ j / 2 := by omega
      have hle := Nat.pow_le_pow_right hq1 this
      omega
    have h_split := lu_split_prime_supply h2 hk hj2 hjn hsj
    have h_split_cast : (Nat.card F : ℝ) ^ j ≤ 4 * (j : ℝ) * ((splitPrimes n K j).card : ℝ) := by
      exact_mod_cast h_split
    have hj_pos : 0 < (j : ℝ) := by positivity
    have hq_pos : 0 < (Nat.card F : ℝ) := by positivity
    have hqj_pos : 0 < (Nat.card F : ℝ) ^ j := by positivity
    have hj2_pos : 0 < 2 * (j : ℝ) := by positivity
    have h_rw : ((splitPrimes n K j).card : ℝ) * (2 / (Nat.card F : ℝ) ^ j) =
        (2 * ((splitPrimes n K j).card : ℝ)) / (Nat.card F : ℝ) ^ j := by ring
    rw [h_rw]
    rw [div_le_div_iff₀ hj2_pos hqj_pos]
    nlinarith
