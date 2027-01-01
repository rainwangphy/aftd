import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteSieveError
import AFTD.Kb.Tcs.OddPrimeSieveRecurrence
import AFTD.Kb.Tcs.OddPrimeSieveLogRounding
import AFTD.Kb.Tcs.FiniteSieveProductSize
import AFTD.Kb.Tcs.OddPrimeSieveResidue

/-!
# odd_prime_sieve_error_eventually

Topic: graphs   Node: 3c28f1fd1b77

Provenance: original. Related work: OP-4714, arXiv:2208.08488 Conjecture 25. An elementary logarithmic sieve estimate for the odd-label transfer argument.

For all sufficiently large n, n ≥ 2 and the following bound holds. Take k = 1 or 2 and a finite set P of primes coprime to k with p² < 2n and ∑1/p ≤ 1/6. For 0 ≤ i < n the count of ki+1 divisible by no member of P differs from n∏(1−1/p) by at most (n/4)(∑(log p)/p)/log(2n).
-/

open Finset in
theorem odd_prime_sieve_error_eventually :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ k.Coprime p ∧ p*p < 2*n) →
      (∑ p ∈ P, 1/(p:ℝ)) ≤ 1/6 →
      let L := Real.log (2*(n:ℝ))
      |(((range n).filter fun i => ∀ p ∈ P, ¬ p ∣ k*i+1).card:ℝ) -
        n*(∏ p ∈ P,(1-1/(p:ℝ)))| * L ≤
        (1/4:ℝ)*n * ∑ p ∈ P, Real.log p / p := by
  obtain ⟨N,hN⟩ := odd_prime_sieve_log_rounding
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨hn2,b⟩ := hN n hn
  refine ⟨hn2,?_⟩
  intro k hk ht P pr sum L
  have lp : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega))
  let E := fun (d : ℕ) (T : Finset ℕ) =>
    ((d:ℝ)*(((range n).filter fun i => d ∣ k*i+1 ∧ ∀ q ∈ T, ¬ q ∣ k*i+1).card:ℝ)
      - n*(∏ q ∈ T, (1-1/(q:ℝ)))) * L
  have raw (d : ℕ) (hd : 2 ≤ d) (cd : k.Coprime d) :
      |E d ∅| ≤ min (d:ℝ) n * L := by
    simp only [E,abs_mul,abs_of_nonneg lp,prod_empty,mul_one,notMem_empty,
      false_implies,implies_true,and_true]
    exact mul_le_mul_of_nonneg_right (odd_prime_sieve_residue n k d hk ht
      (by omega) cd) lp
  have z : E 1 ∅ = 0 := by simp [E]
  have w := finite_sieve_error P (fun p h => (pr p h).1) E k (fun p h => (pr p h).2.1)
    (11/10*n) (1/50*n) (by positivity)
    (fun d hd cd => (raw d hd cd).trans (b d hd).1)
    (fun p h => (raw p (pr p h).1.two_le (pr p h).2.1).trans
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) lp).trans
        ((b p (pr p h).1.two_le).2 (pr p h).2.2))) z
    (fun T _ p hp => odd_prime_sieve_recurrence n k L T p (pr p hp).1.pos)
  have size := finite_sieve_product_size P (fun p => 1/(p:ℝ)) (by intros; positivity) sum
  have nn : 0 ≤ ∑ p ∈ P, Real.log p / p :=
    sum_nonneg fun _ _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  simp only [E,abs_mul,abs_of_nonneg lp,Nat.cast_one,one_mul,one_dvd,true_and] at w
  exact w.trans (mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left size (Nat.cast_nonneg n),
      Nat.cast_nonneg (α:=ℝ) n]) nn)
