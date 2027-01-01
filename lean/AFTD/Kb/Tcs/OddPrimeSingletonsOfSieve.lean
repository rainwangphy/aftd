import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeSieveProduct

/-!
# odd_prime_singletons_of_sieve

Topic: graphs   Node: 40aa54cad39e

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

Let a send a finite set S of odd primes r with r² < 2n to primes p ≤ r with 2p² ≤ n. Suppose the sum of r^(log(2)/L−1) in each group is at most 1/p, where L = log(2n). Fix P in the image, meaning a subset of targets, and let R be its preimage in S. Suppose the count of inputs in [1,n] avoiding P is at most n times the product of 1−(1−log p/(3L))/p, and the count of odd labels in [1,2n) avoiding R is at least n times the product of 1−(1+log r/(3L))/r. Then the number of odd labels divisible by any r in R is at most the number of inputs divisible by any p in P.
-/

theorem odd_prime_singletons_of_sieve {n : ℕ}
    (S : Finset ℕ) (a : ℕ → ℕ)
    (pr : ∀ r ∈ S, r.Prime ∧ 2 < r ∧ r*r < 2*n ∧ (a r).Prime ∧ 2*(a r)*(a r) ≤ n ∧ a r ≤ r)
    (cap : ∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r=p),
      (r:ℝ)^(Real.log 2 / Real.log (2*n) - 1)) ≤ 1/(p:ℝ))
    (P : Finset ℕ) (hp : P ⊆ S.image a)
    (upper : (((Finset.range n).filter fun i => ∀ p ∈ P, ¬ p ∣ i+1).card:ℝ) ≤
      n * ∏ p ∈ P, (1-(1-(Real.log p/Real.log (2*(n:ℝ)))/3)/p))
    (lower : let R := S.filter fun r => a r ∈ P
      n * (∏ r ∈ R, (1-(1+(Real.log r/Real.log (2*(n:ℝ)))/3)/r)) ≤
        (((Finset.range n).filter fun i => ∀ r ∈ R, ¬ r ∣ 2*i+1).card:ℝ)) :
      ((Finset.range n).filter (fun i => ∃ r ∈ S, a r ∈ P ∧ r ∣ 2*i+1)).card ≤
        ((Finset.range n).filter (fun i => ∃ p ∈ P, p ∣ i+1)).card := by
  let R := S.filter fun r => a r ∈ P
  have prod := odd_prime_sieve_product S a (fun r h =>
    ⟨(pr r h).2.2.2.1,(pr r h).2.2.2.2.2,(pr r h).2.2.1⟩) cap P hp
  have cmp := upper.trans ((mul_le_mul_of_nonneg_left prod (Nat.cast_nonneg n)).trans
    lower)
  have inv := Nat.cast_le.mp cmp
  have left := Finset.card_filter_add_card_filter_not (s:=Finset.range n)
    (fun i => ∀ r ∈ R, ¬ r ∣ 2*i+1)
  have right := Finset.card_filter_add_card_filter_not (s:=Finset.range n)
    (fun i => ∀ p ∈ P, ¬ p ∣ i+1)
  simp only [not_forall,not_not,exists_prop] at left right
  have eq : ((Finset.range n).filter fun i => ∃ r ∈ R, r ∣ 2*i+1) =
      (Finset.range n).filter (fun i => ∃ r ∈ S, a r ∈ P ∧ r ∣ 2*i+1) := by
    ext i
    simp [R,and_assoc]
  rw [eq] at left
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right inv _).trans (le_of_eq (left.trans right.symm)))
