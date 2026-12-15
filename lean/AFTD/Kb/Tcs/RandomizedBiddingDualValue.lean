import AFTD.Prelude

/-!
# randomized_bidding_dual_value

Topic: online_algorithms   Node: bc5ed51f8ef2

Provenance: original. Related work: Chrobak et al., Incremental Medians via Online Bidding, arXiv:cs/0504103, Theorems 1(b) and 2(b), and Meng, arXiv:2612.13287, §§2.3 and 7. Related sharp Nash inequality of Carlen and Loss. This finite asymptotic is an AFTD conjecture.

For a natural n, take the real supremum of all terminal values A(n) of real sequences d,A,w on the naturals such that d(0)=A(0)=0, and for all i<j≤n, d(i)<d(j), A(i)≤A(j), and A(j)−A(i)≤w(i)d(j). The w(i) are nonnegative and nonincreasing for 0≤i<n and the sum over 0≤i<n of (d(i+1)−d(i))w(i) equals 1. Entries outside those ranges are unconstrained. Use Lean's real supremum, including its empty-set convention.
-/

noncomputable def randomized_bidding_dual_value (n : ℕ) : ℝ := sSup {r : ℝ | ∃ d A w : ℕ → ℝ,
    d 0 = 0 ∧ A 0 = 0 ∧
    (∀ i j, i < j → j ≤ n → d i < d j ∧ A i ≤ A j ∧ A j - A i ≤ w i * d j) ∧
    (∀ i, i < n → 0 ≤ w i) ∧ (∀ i j, i ≤ j → j < n → w j ≤ w i) ∧
    (∑ i ∈ Finset.range n, (d (i+1) - d i) * w i) = 1 ∧ r = A n}
