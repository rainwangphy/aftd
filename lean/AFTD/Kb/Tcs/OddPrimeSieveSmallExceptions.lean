import AFTD.Prelude
import AFTD.Tactic.NumBounds

/-!
# odd_prime_sieve_small_exceptions

Topic: graphs   Node: 73775c5287f6

Provenance: original. Related work: OP-4714, arXiv:2208.08488 Conjecture 25. Exceptions to a proposed all-order sieve bound discovered while testing the assignment approach.

Write L = log(2n). At n = 9,11,13 and p = 2, and also at n = 20 and p = 3, more than n(1−(1−log p/(3L))/p) integers in [1,n] avoid p. At n = 5 and r = 3, fewer than n(1−(1+log r/(3L))/r) positive odd integers below 2n avoid r.
-/

theorem odd_prime_sieve_small_exceptions :
    (∀ n ∈ ({9,11,13} : Finset ℕ),
      let L := Real.log (2*(n:ℝ))
      n * (∏ p ∈ ({2} : Finset ℕ), (1-(1-(Real.log p/L)/3)/p)) <
        (((Finset.range n).filter fun i => ∀ p ∈ ({2} : Finset ℕ), ¬ p ∣ i+1).card:ℝ)) ∧
    ((20:ℝ) * (∏ p ∈ ({3} : Finset ℕ), (1-(1-(Real.log p/Real.log (2*(20:ℝ)))/3)/p)) <
      (((Finset.range 20).filter fun i => ∀ p ∈ ({3} : Finset ℕ), ¬ p ∣ i+1).card:ℝ)) ∧
    ((((Finset.range 5).filter fun i => ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ 2*i+1).card:ℝ) <
      5*(∏ r ∈ ({3} : Finset ℕ), (1-(1+(Real.log r/Real.log (2*(5:ℝ)))/3)/r))) := by
  refine ⟨?_,?_,?_⟩
  · intro n hn L
    have count : ((Finset.range n).filter fun i => ∀ p ∈ ({2} : Finset ℕ), ¬ p ∣ i+1).card =
        (n+1)/2 := by
      fin_cases hn <;> decide
    rw [count,Finset.prod_singleton]
    unfold L
    fin_cases hn <;> norm_num <;> num_ineq
  · have count : ((Finset.range 20).filter fun i => ∀ p ∈ ({3} : Finset ℕ), ¬ p ∣ i+1).card =
        14 := by decide
    rw [count,Finset.prod_singleton]
    norm_num
    num_ineq
  have count : ((Finset.range 5).filter fun i => ∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ 2*i+1).card =
      3 := by decide
  rw [count,Finset.prod_singleton]
  norm_num
  num_ineq
