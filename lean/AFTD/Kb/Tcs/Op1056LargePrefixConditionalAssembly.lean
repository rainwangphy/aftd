import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056LargePrefixBudgetSplit
import AFTD.Kb.Tcs.Op1056CompressedInformationLinearTail
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op1056_large_prefix_conditional_assembly

Topic: combinatorics   Node: 3829f75c91be

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; conditional assembly using op1056_large_prefix_budget_split and op1056_compressed_information_linear_tail.

Let a be a nondecreasing sequence of at least-two alphabet sizes and let l immediately precede j≥2. Suppose the recursive inequality fails at j, all later inequalities hold, and a(l)≥2^(2 t!+1). Put S for the sum of deficits before j other than at l and P for their product. Suppose there is m between a(l) and a(l)+t! coprime to every positive integer below t, and P≤2^S. Suppose also the indicated tag and affine tail-capacity implications, and that every such m with adequate check capacities gives a non-well-covered power. Then the power t-j of the complete-graph product is not well-covered.
-/

theorem op1056_large_prefix_conditional_assembly (t : ℕ) (a : Fin t → ℕ)
    (l j : Fin t) (hl : l.val+1 = j.val) (hj : 2 ≤ j.val)
    (ha : ∀ i, 2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Finset.Iio j, (a i-1))
    (tail : ∀ k, j < k → 1+∑ i∈Finset.Iio k, (a i-1) ≤ a k)
    (large : 2^(2*t.factorial+1) ≤ a l)
    (modulus : ∃ m, a l ≤ m ∧ m ≤ a l+t.factorial ∧
      ∀ k : ℕ, 1 ≤ k → k < t → Nat.Coprime k m)
    (productBound : (∏ i∈(Finset.Iio j).erase l, a i) ≤
      2^(∑ i∈(Finset.Iio j).erase l, (a i-1)))
    (tagCap : ∀ m, 2*m ≤ (∑ i∈Finset.Iio j, (a i-1))+(a j-1)+1 →
      ∀ k, j < k → (k.val-j.val+1)*m ≤ a k)
    (affineCap : ∀ c q, 0 < c → c+2*q ≤ (∑ i∈Finset.Iio j, (a i-1))+(a j-1)+1 →
      ∀ k, j < k → c+(k.val-j.val+1)*q ≤ a k)
    (unitObstruction : ∀ m, 2 ≤ m →
      (∀ k : ℕ, 1 ≤ k → k < t → Nat.Coprime k m) →
      (∀ i, i < j → a i ≤ m) →
      (∀ i, j < i → (i.val-j.val+1)*m ≤ a i) →
      ¬simple_graph_is_well_covered
        (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val))) :
    ¬simple_graph_is_well_covered
      (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  have lj : l < j := by change l.val < j.val; omega
  have lm : l ∈ Finset.Iio j := Finset.mem_Iio.mpr lj
  let S := ∑ i∈(Finset.Iio j).erase l, (a i-1)
  let P := ∏ i∈(Finset.Iio j).erase l, a i
  have sums : S+(a l-1)=∑ i∈Finset.Iio j, (a i-1) := by
    exact Finset.sum_erase_add (Finset.Iio j) (fun i => a i-1) lm
  have cpos : 0 < a l := by have := ha l; omega
  have cd : a l ≤ a j := mono lj.le
  obtain ⟨m,mc,mb,mu⟩ := modulus
  have input (i : Fin t) (hi : i < j) : a i ≤ m := by
    have il : i ≤ l := by change i.val ≤ l.val; change i.val < j.val at hi; omega
    exact (mono il).trans mc
  rcases op1056_large_prefix_budget_split (a l) (a j) S P m t.factorial cpos cd mb productBound large with fit | sparse
  · have hmc : 2 ≤ m := (ha l).trans mc
    apply unitObstruction m hmc mu input
    apply tagCap m
    have := ha l
    have := ha j
    omega
  · have small : P ≤ a j := by omega
    apply op1056_compressed_information_linear_tail a l j lj ha mono fail small
    apply affineCap (a l) (P-1) cpos
    have := ha l
    have := ha j
    omega
