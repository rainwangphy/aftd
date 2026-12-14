import AFTD.Prelude
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuMonicMarkedFactorIdentity
import AFTD.Kb.Tcs.LuMarkedPrimeOneStep
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuEdgeDivisorMean
import AFTD.Kb.Tcs.G

/-!
# lu_large_prime_mass

Topic: graphs   Node: 62c6578db21a

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. Prime factor counts for the pooled prefix comparison, following lu_layer_growth and the polynomial sieve in lu_edge_divisor_mean.

For m≥2, the root count LUPoly.amount n K b m dominates the sum over all monic primes p of degree j in (m/2,m] of rho n K p times LUPoly.amount n K b (m−j).
-/

namespace LUMark
open Polynomial LUCount LUPoly Finset Classical
variable {F : Type} [Field F] [Finite F] {p D E : F[X]} {m : ℕ}
noncomputable section

def bigPrimes (F : Type) [Field F] [Finite F] (m : ℕ) :=
  (allP F m).filter fun p => m < 2*p.natDegree

lemma one_large (hd : D ∈ mons F m) :
    ∑ p ∈ bigPrimes F m, multiplicity p D ≤ 1 := by
  obtain ⟨hm,h⟩ := mem_mons.mp hd
  have eq := (degree_partition hm h.le).trans h
  have lt : (m+1) * (∑ p ∈ bigPrimes F m, multiplicity p D) ≤ 2*m := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ bigPrimes F m, 2 * (p.natDegree*multiplicity p D) := by
        refine sum_le_sum fun p hp => ?_
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (mem_filter.mp hp).2
      _ ≤ ∑ p ∈ allP F m, 2 * (p.natDegree*multiplicity p D) :=
        sum_le_sum_of_subset (filter_subset ..)
      _ = 2*m := by rw [←mul_sum,eq]
  by_contra! g
  have u := Nat.mul_le_mul_left (m+1) g
  omega

lemma high_only (G : F[X] → ℝ) (m : ℕ) (hg : ∀ D, 0 ≤ G D) :
    ∑ p ∈ bigPrimes F m, ∑ E ∈ mons F (m-p.natDegree), G (E*p) ≤ monicMass G m := by
  calc
    _ = ∑ p ∈ bigPrimes F m, primeMass G p m := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      obtain ⟨h,l⟩ := mem_allP.mp a
      have e := mark_step G h (m-p.natDegree)
      rw [Nat.add_sub_of_le l] at e
      rw [e]
      apply sum_congr rfl
      intro E he
      obtain ⟨hm,hd⟩ := mem_mons.mp he
      have ne : ¬ p ∣ E := fun h => by have := natDegree_le_of_dvd h hm.ne_zero; omega
      rw [multiplicity_eq_zero.mpr ne,Nat.cast_zero,zero_add,one_mul]
    _ ≤ _ := by
      simp only [primeMass,monicMass]
      rw [sum_comm]
      apply sum_le_sum
      intro D hd
      rw [←sum_mul,←Nat.cast_sum]
      exact mul_le_of_le_one_left (hg D) (by exact_mod_cast one_large hd)
end
end LUMark

open Polynomial Finset LUCount LUPoly LUMark in
theorem lu_large_prime_mass {F : Type} [Field F] [Fintype F]
    (n : ℕ) (K : F) (b m : ℕ) (hm : 2 ≤ m) :
    ∑ p ∈ bigPrimes F m, rho n K p * (amount n K b (m-p.natDegree) : ℝ) ≤
      (amount n K b m : ℝ) := by
  rw [←root_mass_eq]
  apply le_trans _ (high_only (rootWeight n K b) m (fun _ => rho_pos ..))
  apply le_of_eq
  apply sum_congr rfl
  intro p hp
  obtain ⟨a,big⟩ := mem_filter.mp hp
  have h := (mem_allP.mp a).1
  rw [←root_mass_eq,monicMass,mul_sum]
  apply sum_congr rfl
  intro E he
  obtain ⟨hm',hd⟩ := mem_mons.mp he
  have hc : IsCoprime (X^b*E) p := by
    refine (h.2.coprime_iff_not_dvd.mpr fun dv => ?_).symm
    rcases h.2.prime.dvd_mul.mp dv with e|e
    · have := natDegree_le_of_dvd (h.2.prime.dvd_of_dvd_pow e) X_ne_zero
      rw [natDegree_X] at this
      omega
    · have := natDegree_le_of_dvd e hm'.ne_zero
      omega
  rw [rootWeight,rootWeight,←mul_assoc (X^b),rho_mul n K _ _ ((monic_X_pow b).mul hm') h.1 hc,
    mul_comm]
