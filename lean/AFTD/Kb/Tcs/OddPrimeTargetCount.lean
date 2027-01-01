import AFTD.Prelude

/-!
# odd_prime_target_count

Topic: graphs   Node: 548b978da848

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Given finite sets T ⊆ P of primes and natural n, at least floor(n divided by the product over T) indices i in Fin n have all of T among the members of P dividing i+1.
-/

theorem odd_prime_target_count {n : ℕ} (P T : Finset ℕ) (sub : T ⊆ P)
    (pr : ∀ p ∈ P, p.Prime) :
    n / (∏ p ∈ T,p) ≤ (Finset.univ.filter (fun i : Fin n =>
      T ⊆ P.filter (fun p => p ∣ i.val+1))).card := by
  rw [← Nat.card_multiples]
  apply le_of_eq
  symm
  refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
  · intro i hi
    have ht := (Finset.mem_filter.mp hi).2
    have fac : T ⊆ (i.val+1).primeFactors := by
      intro p hp
      exact (Nat.mem_primeFactors_of_ne_zero (Nat.succ_ne_zero i.val)).mpr
        ⟨pr _ (sub hp), (Finset.mem_filter.mp (ht hp)).2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id fac) (Nat.prod_primeFactors_dvd _)⟩
  intro j hj
  obtain ⟨h,d⟩ := Finset.mem_filter.mp hj
  refine ⟨⟨j, Finset.mem_range.mp h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
  intro p hp
  exact Finset.mem_filter.mpr ⟨sub hp, dvd_trans (Finset.dvd_prod_of_mem id hp) d⟩
