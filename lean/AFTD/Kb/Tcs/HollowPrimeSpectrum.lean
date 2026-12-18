import AFTD.Prelude
import AFTD.Kb.Tcs.IsPHollow

/-!
# hollow_prime_spectrum

Topic: combinatorics   Node: aef43566b150

Provenance: formalization of a published result. Source: arXiv:2612.26343, Sec. 1.2

The prime spectrum S_{N,t} is the set of prime numbers p such that there exists a p-hollow subset S of (Fin t → ZMod p) of cardinality at least N.
-/

/-- The prime spectrum S_{N,t} of primes p where (Fin t → ZMod p) has a p-hollow subset of cardinality at least N. -/
def hollow_prime_spectrum (N : ℕ) (t : ℕ) : Set ℕ := {p : ℕ | Nat.Prime p ∧ ∃ S : Finset (Fin t → ZMod p), is_p_hollow p S ∧ N ≤ S.card}
