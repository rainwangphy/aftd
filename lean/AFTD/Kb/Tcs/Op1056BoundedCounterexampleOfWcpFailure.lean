import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056LargePrefixRecursiveTailObstruction
import AFTD.Kb.Tcs.Op1056LargeSuffixWcpPrefix
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op1056_bounded_counterexample_of_wcp_failure

Topic: combinatorics   Node: 4b1d4aee0baf

Provenance: original. Related work: OP-1056, Conjecture 5.6 of arXiv:2611.03956. Section 5.2 provides sufficient obstructions and verifies bounded-order examples.

Let t be a natural number. Suppose a nondecreasing length-t list of alphabet sizes at least two gives a Cartesian product of complete graphs whose every positive power is well-covered. Suppose at some zero-based index i of at least two the alphabet size is at most the sum of all earlier alphabet sizes minus one per earlier alphabet. Then some length n at most t admits a nondecreasing list b of alphabet sizes between two and (t times 2 raised to (2 times t factorial plus 1), plus 2) raised to ((t+1) raised to t), inclusive. Every positive power of the product of the corresponding complete graphs for b is well-covered, and some zero-based index j of at least two in b again has alphabet size at most the sum of the earlier alphabet deficits, where the deficit of an alphabet of size m is m-1.
-/

theorem op1056_bounded_counterexample_of_wcp_failure
    (t : ℕ) (a : Fin t → ℕ) (lo : ∀ i, 2 ≤ a i) (mono : Monotone a)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a))
    (bad : ∃ i : Fin t, 2 ≤ i.val ∧ a i ≤ ∑ k∈Finset.Iio i, (a k-1)) :
    ∃ n ≤ t, ∃ b : Fin n → ℕ,
      (∀ i, 2 ≤ b i ∧ b i ≤ (t*2^(2*t.factorial+1)+2)^((t+1)^t)) ∧ Monotone b ∧
      simple_graph_has_well_covered_powers (cartesian_product_complete_graphs b) ∧
      ∃ j : Fin n, 2 ≤ j.val ∧ b j ≤ ∑ k∈Finset.Iio j, (b k-1) := by
  classical
  let failures := Finset.univ.filter (fun i : Fin t => 2 ≤ i.val ∧ a i ≤ ∑ k∈Finset.Iio i, (a k-1))
  obtain ⟨i,hi⟩ := bad
  have nonempty : failures.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := failures.max' nonempty
  have mem : j ∈ failures := Finset.max'_mem _ _
  obtain ⟨hj,hfail⟩ := (Finset.mem_filter.mp mem).2
  have tail (k : Fin t) (hk : j < k) : 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k := by
    by_contra! h
    have hkv : j.val < k.val := hk
    have km : k∈failures := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega⟩
    exact (not_le_of_gt hk) (Finset.le_max' _ _ km)
  let l : Fin t := ⟨j.val-1,by have := j.isLt; omega⟩
  have prev : l.val+1=j.val := by dsimp [l]; omega
  let C := 2^(2*t.factorial+1)
  have small : a l < C := by
    by_contra! large
    apply op1056_large_prefix_recursive_tail_obstruction t a l j prev hj lo mono hfail tail large
    exact wc _ (by have := j.isLt; omega)
  let B := t*C+2
  have head (k : Fin t) (hk : k ≤ j) : a k ≤ B := by
    have upper (i : Fin t) (h : i<j) : a i-1 ≤ C := by
      have il : i ≤ l := by change i.val ≤ l.val; change i.val < j.val at h; omega
      have := mono il; omega
    have H : (∑ i∈Finset.Iio j,(a i-1)) ≤ j.val*C := by
      calc _ ≤ ∑ _i∈Finset.Iio j,C := Finset.sum_le_sum (fun i h => upper i (Finset.mem_Iio.mp h))
           _ = _ := by simp
    have T := Nat.mul_le_mul_right C (Nat.le_of_lt j.isLt)
    have := mono hk
    dsimp only [B]; omega
  let prefixProduct (k : ℕ) (hk : k ≤ t) := ∏ i : Fin k, a (i.castLE hk)
  let stop (k : ℕ) := ∃ hk : k ≤ t, j.val < k ∧ ∀ i : Fin t,k ≤ i.val → prefixProduct k hk ≤ a i
  have last : stop t := ⟨le_rfl,j.isLt,fun i h => (Nat.not_le_of_lt i.isLt h).elim⟩
  have ex : ∃ k, stop k := ⟨t,last⟩
  let n := Nat.find ex
  obtain ⟨hn,jn,cut⟩ : stop n := Nat.find_spec ex
  let b (i : Fin n) := a (i.castLE hn)
  have growth (k : Fin t) (hk : k.val < n) (jk : j < k) : a k < prefixProduct k.val k.isLt.le := by
    by_contra! ge
    have hit : stop k.val := ⟨k.isLt.le,jk,fun i h => ge.trans (mono (show k ≤ i from h))⟩
    exact hk.not_ge (Nat.find_min' ex hit)
  let H (k : ℕ) := B^((t+1)^k)
  have base : 1 ≤ B := by dsimp [B]; omega
  have step (k : ℕ) : H (k+1)=(H k)^(t+1) := by simp only [H,←Nat.pow_mul,pow_succ (t+1)]
  have pos (k : ℕ) : 0 < H k := Nat.pow_pos (by omega)
  have inc (k : ℕ) : H k ≤ H (k+1) := by
    rw [step]; simpa using Nat.pow_le_pow_right (pos k) (show 1 ≤ t+1 by omega)
  have Bsmall (k : ℕ) : B ≤ H k := by
    induction k with
    | zero => simp [H]
    | succ k ih => exact ih.trans (inc k)
  have bound (k : ℕ) : ∀ i : Fin t, i.val < n → i.val < k → a i ≤ H k := by
    induction k with
    | zero => intro i _ h; omega
    | succ k ih =>
      intro i hi h
      by_cases before : i.val < k
      · exact (ih i hi before).trans (inc k)
      have ik : i.val=k := by omega
      by_cases ij : i ≤ j
      · exact (head i ij).trans (Bsmall _)
      have prodBound : prefixProduct i.val i.isLt.le ≤ (H k)^i.val := by
        calc _ ≤ ∏ _z : Fin i.val,H k := by
                apply Finset.prod_le_prod'
                intro z _
                apply ih (z.castLE i.isLt.le) <;> change z.val < _ <;> have := z.isLt <;> omega
             _ = _ := by simp
      rw [step]
      exact (growth i hi (lt_of_not_ge ij)).le.trans
        (prodBound.trans (Nat.pow_le_pow_right (pos k) (by have := i.isLt; omega)))
  let j' : Fin n := ⟨j.val,jn⟩
  have transfer : (∑ i∈Finset.Iio j', (b i-1))= ∑ i∈Finset.Iio j, (a i-1) := by
    apply Finset.sum_bij (fun i _ => i.castLE hn)
    · intro i hi; exact Finset.mem_Iio.mpr (show i < j' from Finset.mem_Iio.mp hi)
    · intro i _ k _ h; exact Fin.ext (congrArg (fun z : Fin t => z.val) h)
    · intro i hi
      have ij : i.val < j.val := (show i < j from Finset.mem_Iio.mp hi)
      exact ⟨⟨i.val,by omega⟩,Finset.mem_Iio.mpr (show i.val < j.val from ij),rfl⟩
    · intro i _; rfl
  refine ⟨n,hn,b,fun i => ⟨lo _,bound t _ i.isLt ((i.castLE hn).isLt)⟩,
    fun _ _ h => mono h,op1056_large_suffix_wcp_prefix t n hn a cut wc,j',hj,?_⟩
  rw [transfer]; exact hfail
