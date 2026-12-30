import AFTD.Prelude

/-!
# kneser_overlap_critical_mark_obstruction

Topic: combinatorics   Node: 392b3f5e0391

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. The first critical layer of the marked-shadow argument, m=2b+s.

For natural b,s put m=2b+s. Define R(j) successively on the ranges j<b, j=b, b<j<b+s, j=b+s, j>b+s by binomial(m,j), binomial(m−1,j)+binomial(m−2,b−2), binomial(m−1,j), binomial(m−2,j−1), and zero. Define D(t,j) to be binomial(m,j) if j≤t, otherwise binomial(m−1,j) if j+t<m, otherwise zero. For weights v, the first cost is the sum over j from 0 to m of v(j)R(2b−j) for j<b and v(j)R(j) otherwise, plus v(b)binomial(m−2,b) and minus v(b)binomial(m−1,b−1). Compare the sum of v(j)D(t,2b−j) for j<l and v(j)D(t,j) otherwise over the same ranks for all naturals t≤b and l≤min(t+1,2b−t). For b=2,s=1 with weight one at 2 and 3 and zero elsewhere the first cost is 9 and every comparison is at least 10. For b=5,s=2 with v(j)=binomial(11,j) it is 702702 and every comparison is at least 705432. Natural subtractions truncate at zero.
-/

open Finset in
theorem kneser_overlap_critical_mark_obstruction :
    let R (b s j : ℕ) :=
      if j < b then Nat.choose (2*b+s) j else
      if j = b then Nat.choose (2*b+s-1) j + Nat.choose (2*b+s-2) (b-2) else
      if j < b+s then Nat.choose (2*b+s-1) j else
      if j = b+s then Nat.choose (2*b+s-2) (j-1) else 0
    let D (b s t j : ℕ) := if j ≤ t then Nat.choose (2*b+s) j else
      if j+t < 2*b+s then Nat.choose (2*b+s-1) j else 0
    let cost (b s : ℕ) (v : ℕ → ℕ) :=
      (∑ j ∈ range (2*b+s+1), v j * (if j < b then R b s (2*b-j) else R b s j)) +
        v b * Nat.choose (2*b+s-2) b - v b * Nat.choose (2*b+s-1) (b-1)
    let test (b s : ℕ) (v : ℕ → ℕ) (t l : ℕ) :=
      ∑ j ∈ range (2*b+s+1), v j * D b s t (if j < l then 2*b-j else j)
    let u (j : ℕ) := if j = 2 ∨ j = 3 then 1 else 0
    let v (j : ℕ) := Nat.choose 11 j
    cost 2 1 u = 9 ∧ (∀ t ≤ 2, ∀ l ≤ min (t+1) (4-t), 10 ≤ test 2 1 u t l) ∧
    cost 5 2 v = 702702 ∧ (∀ t ≤ 5, ∀ l ≤ min (t+1) (10-t), 705432 ≤ test 5 2 v t l) := by
  intro R D cost test u v
  refine ⟨?_,?_,?_,?_⟩
  · unfold cost R u
    decide +kernel
  · intro t ht l hl
    unfold test D u
    interval_cases t <;> norm_num at hl <;> interval_cases l <;> decide +kernel
  · unfold cost R v
    decide +kernel
  intro t ht l hl
  unfold test D v
  interval_cases t <;> norm_num at hl <;> interval_cases l <;> decide +kernel
