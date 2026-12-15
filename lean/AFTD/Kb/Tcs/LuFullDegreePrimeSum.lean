import AFTD.Prelude
import AFTD.Kb.Tcs.LuDegreePrimeRootEstimate
import AFTD.Kb.Tcs.LuManyIrreducibles

/-!
# lu_full_degree_prime_sum

Topic: graphs   Node: 18199ee21e28

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Exact form of the change of variables in lu_degree_prime_root_estimate for the split test with a variable prime factor.

In a degree-j extension E of a finite field F and for any natural-valued function G on F[X], summing G of the minimal polynomial over elements of full degree equals j times the sum of G over degree-j monic irreducibles.
-/

set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

open Polynomial Finset Classical LUCount in
theorem lu_full_degree_prime_sum {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {j : ℕ} (he : Module.finrank F E = j) (G : F[X] → ℕ) :
    (∑ x ∈ (univ : Finset E) with (minpoly F x).natDegree=j, G (minpoly F x)) =
      j * ∑ Q ∈ primes F j, G Q := by
  classical
  let S := univ.filter fun x : E => (minpoly F x).natDegree=j
  have hh (x : E) (hx : x∈S) : minpoly F x ∈ primes F j := by
    have hi := Algebra.IsIntegral.isIntegral (R:=F) x
    exact mem_primes.mpr ⟨minpoly.monic hi,minpoly.irreducible hi,(mem_filter.mp hx).2⟩
  have hf (P : F[X]) (hP : P ∈ primes F j) : (S.filter fun x => minpoly F x=P).card = j := by
    obtain ⟨hm,hi,hd⟩ := mem_primes.mp hP
    let U := P.map (algebraMap F E)
    have z : U ≠ 0 := map_ne_zero hm.ne_zero
    have dv : U ∣ X^Nat.card E-X := by
      have t := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
      have a := Polynomial.map_dvd (algebraMap F E) t
      rw [hd,←he] at a
      rw [Module.natCard_eq_pow_finrank (K:=F)]
      simpa [U] using a
    have split : U.Splits := Polynomial.splits_X_pow_nat_card_sub_X.of_dvd
      (FiniteField.X_pow_card_sub_X_ne_zero E Finite.one_lt_card) dv
    have sep : U.Separable := (separable_map _).mpr (PerfectField.separable_of_irreducible hi)
    have e : S.filter (fun x => minpoly F x=P) = U.roots.toFinset := by
      ext x
      rw [mem_filter,Multiset.mem_toFinset,mem_roots z]
      change _ ↔ (P.map (algebraMap F E)).eval x = 0
      rw [eval_map,←aeval_def]
      exact ⟨fun t => by rw [←t.2,minpoly.aeval], fun t => by
        have v := (minpoly.eq_of_irreducible_of_monic hi t hm).symm
        exact ⟨mem_filter.mpr ⟨mem_univ _,by rw [v,hd]⟩,v⟩⟩
    rw [e,Multiset.toFinset_card_of_nodup (nodup_roots sep),←split.natDegree_eq_card_roots]
    simp [U,hd]
  rw [←sum_fiberwise_of_maps_to hh (fun x => G (minpoly F x)),mul_sum]
  refine sum_congr rfl fun P hP => ?_
  rw [sum_congr (s₁:=S.filter fun x => minpoly F x=P) rfl
    (g:=fun _ => G P) (fun x hx => congrArg G (mem_filter.mp hx).2),sum_const,hf P hP,smul_eq_mul]
