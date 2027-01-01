import AFTD.Prelude

/-!
# odd_label_anchors

Topic: graphs   Node: dc4a73bcf989

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

For n a natural number, a a function on naturals, and i in Fin n, the finset odd_label_anchors a i is the image under a of the prime divisors r of 2i+1 for which 3r < 2n.
-/

/-- Input primes required by the nontrivial stars of an odd label. -/
def odd_label_anchors {n : ℕ} (a : ℕ → ℕ) (i : Fin n) : Finset ℕ :=
  ((2 * i.val + 1).primeFactors.filter fun r => 3 * r < 2 * n).image a
