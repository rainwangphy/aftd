import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeDisjointReciprocalsFrom

/-!
# odd_prime_disjoint_reciprocals

Topic: graphs   Node: 9c7aa4f7aa96

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

For a finite family of pairwise disjoint sets of primes containing at least two primes each, the sum of the reciprocals of the products is at most 1/2.
-/

theorem odd_prime_disjoint_reciprocals (Γ : Finset (Finset ℕ))
    (valid : ∀ Q ∈ Γ, 2 ≤ Q.card ∧ ∀ q ∈ Q, q.Prime)
    (dis : ∀ P ∈ Γ, ∀ Q ∈ Γ, P ≠ Q → Disjoint P Q) :
    (∑ Q ∈ Γ, 1/((∏ q ∈ Q, q : ℕ) : ℝ)) ≤ (1/2:ℝ) := by
  simpa using odd_prime_disjoint_reciprocals_from Γ valid dis 2 (by decide)
    (fun Q hQ q hq => ((valid Q hQ).2 q hq).two_le)
