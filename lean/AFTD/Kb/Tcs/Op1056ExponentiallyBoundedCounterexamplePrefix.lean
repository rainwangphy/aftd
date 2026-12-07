import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056RecursiveSuffixGeometricWcpPrefix
import AFTD.Kb.Tcs.Op1056LastFailureExponentialDeficit
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op1056_exponentially_bounded_counterexample_prefix

Topic: combinatorics   Node: 26857f8b0383

Provenance: original. Related work: OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. At the last failure use a primorial modulus on the short projection window, or a uniform support estimate if the largest information digit dominates. Bound the deficit through the failure. Across the recursive suffix track all binomial support sums by binomial recurrence and drop the suffix at the first crossing of a geometric bound.

Let t be a natural number and a a nondecreasing list of t natural alphabet sizes each at least two. Assume all positive graph powers of the Cartesian product of the complete graphs of these sizes are well-covered. Assume there exists a zero-based index i of value at least two with a(i) at most the sum of a(k)-1 over k<i. Then there exists a natural h at most t for which the original first h alphabets form a nondecreasing list b having all of the following properties. For every i<h, two is at most b(i) and b(i) is at most 2^(12h). Every positive graph power of the corresponding product of complete graphs is well-covered. There is a zero-based index j<h of value at least two with b(j) at most the sum of b(k)-1 over k<j.
-/

theorem op1056_exponentially_bounded_counterexample_prefix (t : ℕ) (a : Fin t → ℕ)
    (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a))
    (failure : ∃ i : Fin t,2 ≤ i.val ∧ a i ≤ ∑ k∈Finset.Iio i,(a k-1)) :
    ∃ h : ℕ,∃ ht : h ≤ t,
      let b := fun i : Fin h => a (i.castLE ht)
      (∀ i,2 ≤ b i ∧ b i ≤ 2^(12*h)) ∧ Monotone b ∧
      simple_graph_has_well_covered_powers (cartesian_product_complete_graphs b) ∧
      ∃ j : Fin h,2 ≤ j.val ∧ b j ≤ ∑ k∈Finset.Iio j,(b k-1) := by
  classical
  let F := Finset.univ.filter (fun i : Fin t => 2 ≤ i.val ∧ a i ≤ ∑ k∈Finset.Iio i,(a k-1))
  obtain ⟨i,hi⟩ := failure
  have nz : F.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := F.max' nz
  have mem : j∈F := Finset.max'_mem _ _
  obtain ⟨hj,fail⟩ := (Finset.mem_filter.mp mem).2
  have tail (k : Fin t) (hk : j < k) : 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k := by
    by_contra! h
    have hv : j.val < k.val := hk
    have km : k∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega⟩
    exact hk.not_ge (Finset.le_max' _ _ km)
  let D := (∑ i∈Finset.Iio j,(a i-1))+(a j-1)
  have db : D ≤ 2^(11*j.val+9) := op1056_last_failure_exponential_deficit t a j hj lo mono fail tail
    (wc _ (by have := j.isLt; omega))
  obtain ⟨h,ht,jh,ww,total⟩ := op1056_recursive_suffix_geometric_wcp_prefix t a j tail wc
  let b (u : Fin h) := a (u.castLE ht)
  let j' : Fin h := ⟨j.val,jh⟩
  have eq : j'.castLE ht=j := rfl
  have sum : (∑ u∈Finset.Iio j',(b u-1))=∑ u∈Finset.Iio j,(a u-1) := by
    apply Finset.sum_bij (fun k _ => k.castLE ht)
    · exact fun k hk => Finset.mem_Iio.mpr (show k < j' from Finset.mem_Iio.mp hk)
    · intro k _ q _ e; exact Fin.ext (congrArg (fun z : Fin t => z.val) e)
    · intro k hk
      have kj : k.val < j.val := (show k < j from Finset.mem_Iio.mp hk)
      exact ⟨⟨k.val,kj.trans jh⟩,Finset.mem_Iio.mpr (show k.val < j'.val from kj),rfl⟩
    · intro k _; rfl
  have allD : (∑ i : Fin h,(b i-1)) ≤ 2^h*D := total h le_rfl jh
  have ex : h+(11*j.val+9)+1 ≤ 12*h := by omega
  have room := Nat.pow_le_pow_right (by decide : 0 < 2) ex
  rw [pow_succ,pow_add (2:ℕ) h (11*j.val+9)] at room
  have full := allD.trans (Nat.mul_le_mul_left (2^h) db)
  have bound (u : Fin h) : b u ≤ 2^(12*h) := by
    have one : b u-1 ≤ ∑ i : Fin h,(b i-1) := Finset.single_le_sum (f:=fun v => b v-1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    have positive : 0 < 2^h*2^(11*j.val+9) := by positivity
    omega
  exact ⟨h,ht,fun u => ⟨lo _,bound u⟩,fun _ _ lt => mono lt,ww,j',hj,by rw [sum]; exact fail⟩
