import AFTD.Prelude

/-!
# kneser_overlap_cut_bit_failure

Topic: combinatorics   Node: 43e7058ab058

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

At k=7,s=2 with two exclusive blocks of size 5 and six shared points, a pair of rank profiles with exceptional singleton traces costs 7440. The better constant moves cost 7460 and 7500. The best moves using just a single remaining bit for the threshold decision cost 7560 in both directions. A decision at the complementary singletons restores 7440. This comparison uses the displayed sums with the opposite pivots optimized separately.
-/

theorem kneser_overlap_cut_bit_failure :
    let row (p q i a b u v : ℕ) := ∑ j ∈ Finset.range (q+1), if i+j ≤ 7 then
      let r := 7-(i+j)
      (q.choose j)*((if r < a then (p-1).choose r else 0) +
        (if 1 ≤ r ∧ r+b ≤ p then (p-1).choose (r-1) else 0))*
        ((if j < u then 1 else 0) + (if j+v ≤ q then 1 else 0)) else 0
    let pair (h p q i a b u v : ℕ) := row p q i a b u v + row p q (h-i) b a v u
    let old := pair 6 5 5 0 4 2 4 2 + 4 * pair 6 5 5 1 4 2 3 3 +
      2 * pair 6 5 5 1 3 3 4 2 + 15 * pair 6 5 5 2 3 3 3 3 + 20 * row 5 5 3 3 3 3 3
    let m (f : ℕ → ℕ → ℕ) := min (min (f 0 0) (f 0 1)) (min (f 1 0) (f 1 1))
    let R := pair 5 6 5 0 4 3 4 2 + 4 * pair 5 6 5 1 4 3 3 3
    let C := pair 5 5 6 0 4 2 4 3 + 2 * pair 5 5 6 1 3 3 4 3
    let r (i j : ℕ) := m fun x y => pair 5 6 5 1 (3+i) (3+j) (3+x) (2+y)
    let c (i j : ℕ) := m fun x y => pair 5 5 6 1 (3+x) (2+y) (3+i) (3+j)
    let u (i j : ℕ) := pair 5 6 5 2 (3+i) (3+j) 3 3
    let v (i j : ℕ) := pair 5 5 6 2 3 3 (3+i) (3+j)
    old = 7440 ∧
    (∀ i ∈ Finset.range 2, R + r i i + 10*u i i = 7460 ∧
      C + 3*c i i + 10*v i i = 7500) ∧
    R + min (r 0 1) (r 1 0) + 4*u 0 1 + 6*u 1 0 = 7560 ∧
    C + min (3*c 1 0) (c 0 1+2*c 1 0) + 4*v 0 1 + 6*v 1 0 = 7560 ∧
    R + r 1 0 + 10*u 1 1 = old ∧ C + 3*c 1 0 + 10*v 1 1 = old := by
  intro row pair old m R C r c u v
  unfold old R C r c u v m pair row
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
