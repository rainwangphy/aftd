import AFTD.Prelude

/-!
# kneser_overlap_cut_uniform_failure

Topic: combinatorics   Node: 2c72656ee5c8

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

At k=9 with exclusive sizes 7 and 9 and four shared positions, a pair of tables costs 100548. In either endpoint exchange each uniform binary choice at the sole free level loses even after optimizing the two opposite pivots. Separate decisions give 97020 in either direction. The statement checks the explicit cost arrays.
-/

open Finset in
theorem kneser_overlap_cut_uniform_failure :
    let row (p q z a b u v : ℕ) := ∑ j ∈ range (q+1), if j+z ≤ 9 then
      let r := 9-(j+z)
      (q.choose j)*((if r < a then (p-1).choose r else 0) +
        (if 1 ≤ r ∧ r+b ≤ p then (p-1).choose (r-1) else 0))*
        ((if j < u then 1 else 0) + (if j+v ≤ q then 1 else 0)) else 0
    let score (p q n : ℕ) (a t : List ℕ) := ∑ z ∈ range n,
      row p q (z%2+z/2%2+z/4%2+z/8%2)
        (a[z]?.getD 0) (a[n-1-z]?.getD 0) (t[z]?.getD 0) (t[n-1-z]?.getD 0)
    let old := score 7 9 16 [5,4,4,4,5,4,4,3,5,4,4,3,4,4,4,3]
      [7,7,7,6,6,6,6,6,6,6,6,6,6,5,5,5]
    let red (i j r w : ℕ) :=
      score 8 9 8 [5,4+i,5,4,5,4,4+j,4] [7,6+r,6,6,6,6,5+w,5]
    let cut (i j r w : ℕ) :=
      score 7 10 8 [5,4,4,3+r,4+w,4,4,3] [7,7,7,6+i,6+j,6,6,6]
    old = 100548 ∧
    (∀ i ∈ range 2, ∀ r ∈ range 2, ∀ w ∈ range 2,
      102018 ≤ red i i r w ∧ 101430 ≤ cut i i r w) ∧
    red 0 1 1 0 = 97020 ∧ cut 1 0 0 1 = 97020 := by
  intro row score old red cut
  refine ⟨?_,?_,?_,?_⟩
  · unfold old score row
    decide +kernel
  · unfold red cut score row
    intro i hi r hr w hw
    rw [mem_range] at hi hr hw
    interval_cases i <;> interval_cases r <;> interval_cases w <;> decide +kernel
  · unfold red score row
    decide +kernel
  · unfold cut score row
    decide +kernel
