import AFTD.Prelude

/-!
# kneser_bipartite_miss_count

Topic: combinatorics   Node: 954de15f8c0e

Provenance: formalization of a published result. Source: Reza Naserasr and Lujia Wang, A Unified Perspective on the Erdős–Ko–Rado and Kneser–Lovász Theorems, arXiv:2612.42004, Section 2.1.4, formula for H_a before Conjecture 4.

For natural numbers k, s and a, sum over natural indices i strictly below min(s,a+1) the product of binomial(2a+1,a−i) and binomial(2(k−a)+s−2,k−a+i). All subtractions are natural-number subtractions. This defines the term H_a(k,s) on the paper's domain a < k and s ≥ 1.
-/

def kneser_bipartite_miss_count (k s a : ℕ) : ℕ := ∑ i ∈ Finset.range (min s (a + 1)),
    (2 * a + 1).choose (a - i) * (2 * (k - a) + s - 2).choose (k - a + i)
