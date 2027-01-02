import AFTD.Prelude

/-!
# prime_power_multiplicity_set

Topic: elementary_number_theory   Node: dd1c655d9b13

Provenance: formalization of a published result. Source: arXiv:2612.49489, Theorem 1.2 (i)

The set of multiplicities T consists of all non-negative integers m whose i-th base-p digit is zero whenever 0 <= i < k and p^i is not in S, with the additional restriction m < p^k if p^k is not in S (where the units digit has index 0).
-/

/-- The unique multiplicity set T corresponding to a union of gcd classes S modulo p^k. -/
def prime_power_multiplicity_set (p k : ℕ) (S : Set ℕ) : Set ℕ :=
  {m : ℕ | (∀ i < k, p ^ i ∉ S → (m / p ^ i) % p = 0) ∧ (p ^ k ∉ S → m < p ^ k)}
