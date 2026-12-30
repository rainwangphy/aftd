import AFTD.Prelude

/-!
# kneser_overlap_direct_completion_obstruction

Topic: combinatorics   Node: 8d1671229e85

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Experiments 94484 and 94485. Obstruction at k=15, s=2.

For two disjoint blocks of size 15 let C(t,r) count the r-sets having at least t points in the first block. Set W(t)=C(t,15)−C(t,16)+C(t+1,15)+C(t+1,14). The gain 2(C(9,15)+C(9,14)−C(9,16)) of the symmetric two-threshold choice is 7,884,720. This exceeds zero and both direct completion gains W(9)=11,855 and W(10)=−5,948,099.
-/

open Finset in
theorem kneser_overlap_direct_completion_obstruction :
    let C (t r : ℕ) : ℤ := ∑ j ∈ range 16,
      if t ≤ j ∧ j ≤ r then (Nat.choose 15 j : ℤ) * Nat.choose 15 (r-j) else 0
    let W (t : ℕ) := C t 15 - C t 16 + C (t+1) 15 + C (t+1) 14
    let G := 2 * (C 9 15 + C 9 14 - C 9 16)
    G = 7884720 ∧ W 9 = 11855 ∧ W 10 = -5948099 ∧ max 0 (max (W 9) (W 10)) < G := by
  decide +kernel
