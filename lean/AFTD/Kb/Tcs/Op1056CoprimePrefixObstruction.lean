import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056CoprimeChecksThroughRecursiveTail
import AFTD.Kb.Tcs.Op1056CoprimeSystematicCode
import AFTD.Kb.Tcs.Op1056SystematicBlockedFibre
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op1056_coprime_prefix_obstruction

Topic: combinatorics   Node: 18f36a6b2c89

Provenance: original. Related work: OP-1056, well-covered powers of Cartesian products, https://arxiv.org/html/2611.03956 §5.2.

Let t be natural, let a and m each be a function from the zero-based indices Fin t to the natural numbers, and fix an index j. Suppose all a(i) are at least 2 and a is nondecreasing. For every i<j assume a(i) ≤ m(i) ≤ m(j), and assume 2 ≤ m(j) ≤ a(j). For any two distinct i,k ≤ j suppose gcd(m(i),m(k))=1. Assume a(j) ≤ Σ_{i<j}(a(i)−1), and for every k>j assume 1 + Σ_{i<k}(a(i)−1) ≤ a(k). Then the (t−j)-th power of the Cartesian product of the t complete graphs of orders a(i) is not well-covered; j in the exponent denotes its zero-based numeric index.
-/

theorem op1056_coprime_prefix_obstruction (t : ℕ) (a m : Fin t → ℕ) (j : Fin t)
    (ha : ∀ i,2 ≤ a i) (hmono : Monotone a)
    (hin : ∀ i,i < j → a i≤ m i ∧ m i≤ m j) (hj : 2≤ m j ∧ m j ≤ a j)
    (hc : ∀ i,i ≤ j → ∀ k,k ≤ j → i≠k → (m i).Coprime (m k))
    (fail : a j≤∑ i∈Finset.Iio j,(a i-1))
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k) :
    ¬simple_graph_is_well_covered
      (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  have pri (i : Fin t) (hi : i ≤ j) : 2≤ m i ∧ m i ≤ a j := by
    rcases hi.lt_or_eq with h|rfl
    · exact ⟨(ha i).trans (hin i h).1,(hin i h).2.trans hj.2⟩
    · exact hj
  obtain ⟨M,hpre,hpost,hpos,hcop⟩ := op1056_coprime_checks_through_recursive_tail t a m j ha pri hc fail tail
  have inc (i : Fin t) (hi : i∈Finset.Iio j) : a i ≤ M i ∧ M i≤ m j := by
    rw [hpre i (Finset.mem_Iio.mp hi).le]; exact hin i (Finset.mem_Iio.mp hi)
  have exc (i : Fin t) (hi : i∉Finset.Iio j) : m j ≤ M i ∧ M i ≤ a i := by
    have hh : j ≤ i := le_of_not_gt (by simpa using hi)
    rcases hh.lt_or_eq with h|rfl
    · exact ⟨(hj.2.trans (hpost i h).1.le),(hpost i h).2⟩
    · rw [hpre j le_rfl]; exact ⟨le_rfl,hj.2⟩
  obtain ⟨F,hF,hsep⟩ := op1056_coprime_systematic_code t a M (Finset.Iio j) (m j) (by omega) hpos hcop inc exc
  have res := op1056_systematic_blocked_fibre t a ha (Finset.Iio j) j (by simp)
    (fun i h => hmono (le_of_not_gt (by simpa using h))) fail F hF hsep
  simpa using res
