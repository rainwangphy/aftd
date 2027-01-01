import AFTD.Prelude

/-!
# odd_prime_target_rank

Topic: graphs   Node: 7caeda3ef904

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let n be positive and P a finite set of primes with p⁵ ≥ (2n)². Each integer i+1 with i in Fin n is divisible by at most two members of P.
-/

theorem odd_prime_target_rank {n : ℕ} (hn : 1 ≤ n) (P : Finset ℕ)
    (pr : ∀ p ∈ P, p.Prime) (band : ∀ p ∈ P, (2*n)^2 ≤ p^5) (i : Fin n) :
    (P.filter (fun p => p ∣ i.val+1)).card ≤ 2 := by
  let D := P.filter (fun p => p ∣ i.val+1)
  have sub : D ⊆ (i.val+1).primeFactors := by
    intro p hp
    obtain ⟨h,d⟩ := Finset.mem_filter.mp hp
    exact (Nat.mem_primeFactors_of_ne_zero (Nat.succ_ne_zero i.val)).mpr ⟨pr p h,d⟩
  have hd : (∏ p ∈ D, p) ∣ i.val+1 :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id sub) (Nat.prod_primeFactors_dvd _)
  have hle : (∏ p ∈ D, p) ≤ n :=
    (Nat.le_of_dvd (Nat.succ_pos i.val) hd).trans i.isLt
  have cost : (∏ _p ∈ D, (2*n)^2) ≤ ∏ p ∈ D, p^5 :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hp => band p (Finset.mem_filter.mp hp).1)
  rw [Finset.prod_const, Finset.prod_pow] at cost
  change D.card ≤ 2
  by_contra h
  have three : 3 ≤ D.card := by omega
  have pos : 0 < 2*n := by omega
  have absurdity : n^5 < n^5 := by
    calc
      n^5 < (2*n)^5 := Nat.pow_lt_pow_left (by omega) (by decide)
      _ ≤ (2*n)^6 := Nat.pow_le_pow_right pos (by decide)
      _ = ((2*n)^2)^3 := by rw [← pow_mul]
      _ ≤ ((2*n)^2)^D.card := Nat.pow_le_pow_right (pow_pos pos _) three
      _ ≤ (∏ p ∈ D, p)^5 := cost
      _ ≤ n^5 := Nat.pow_le_pow_left hle _
  exact lt_irrefl _ absurdity
