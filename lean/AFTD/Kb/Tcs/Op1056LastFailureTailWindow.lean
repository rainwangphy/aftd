import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056FiniteSupportWindow
import AFTD.Kb.Tcs.Op1056SupportProjectionAcrossSuffix
import AFTD.Kb.Tcs.Op1056RecursiveTailGrowth
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower

/-!
# op1056_last_failure_tail_window

Topic: combinatorics   Node: 7ab50ef62dac

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Conjecture 5.6 and Section 5.2. The support sum at a late lift sees only the first j coordinates, and the recursive tail eventually grows faster than its binomial envelope.

Let j be a zero-based coordinate in any product of t complete graphs such that all coordinates after j satisfy the recursive inequality. Set n to the smaller of t and 5j+3. If power t-j of the full product is well-covered, power n-j on the first n factors is well-covered.
-/

private theorem prefix_sum_eq {t : ℕ} (j : Fin t) (f : Fin t → ℕ) :
    (∑ i : Fin j.val,f (i.castLE j.isLt.le)) = ∑ i∈Finset.Iio j,f i := by
  apply Finset.sum_bij (fun i _ => i.castLE j.isLt.le)
  · exact fun i _ => Finset.mem_Iio.mpr (show (i.castLE j.isLt.le) < j from i.isLt)
  · intro i _ k _ e; exact Fin.ext (congrArg (fun z : Fin t => z.val) e)
  · intro i hi
    exact ⟨⟨i.val,show i < j from Finset.mem_Iio.mp hi⟩,Finset.mem_univ _,rfl⟩
  · intro i _; rfl

private theorem support_prefix_sum (t : ℕ) (j k : Fin t) (jk : j < k) (a : Fin t → ℕ) :
    (∑ i : Fin k.val,(k.val-1-i.val).choose (k.val-j.val)*(a (i.castLE k.isLt.le)-1)) =
      ∑ i : Fin j.val,(k.val-j.val+j.val-1-i.val).choose (k.val-j.val)*(a (i.castLE j.isLt.le)-1) := by
  classical
  let w (i : Fin k.val) := (k.val-1-i.val).choose (k.val-j.val)*(a (i.castLE k.isLt.le)-1)
  let S := Finset.univ.filter (fun i : Fin k.val => i.val < j.val)
  have reduce : (∑ i∈S,w i)=∑ i,w i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ out
    have hi : j.val ≤ i.val := by simpa [S] using out
    have ik := i.isLt
    have jkv : j.val < k.val := jk
    simp [w,Nat.choose_eq_zero_of_lt (show k.val-1-i.val < k.val-j.val by omega)]
  change (∑ i,w i)=_
  rw [←reduce]
  apply Finset.sum_bij (fun i h => (⟨i.val,(Finset.mem_filter.mp h).2⟩ : Fin j.val))
  · intro _ _; exact Finset.mem_univ _
  · intro i _ l _ e; exact Fin.ext (congrArg (fun z : Fin j.val => z.val) e)
  · intro i _
    refine ⟨⟨i.val,i.isLt.trans (show j.val < k.val from jk)⟩,?_,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
  · intro i _
    simp only [w,Nat.sub_add_cancel (show j.val ≤ k.val from jk.le)]
    rfl

theorem op1056_last_failure_tail_window (t : ℕ) (j : Fin t) (a : Fin t → ℕ)
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k)
    (wc : simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val))) :
    let n := min t (5*j.val+3)
    simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs
      (fun i : Fin n => a (i.castLE (Nat.min_le_left _ _)))) (n-j.val)) := by
  classical
  dsimp only
  let n := min t (5*j.val+3)
  have nv : j.val ≤ n := le_min j.isLt.le (by omega)
  apply op1056_support_projection_across_suffix t n j.val nv (min_le_left _ _) a _ wc
  intro k kn
  have kt := k.isLt
  have far : 5*j.val+3 ≤ k.val := by dsimp [n] at kn; omega
  have jk : j < k := by change j.val < k.val; omega
  let D := (∑ i∈Finset.Iio j,(a i-1))+(a j-1)
  have size : (∑ i : Fin j.val,(a (i.castLE j.isLt.le)-1)) ≤ D := by
    rw [prefix_sum_eq j (fun i => a i-1)]; dsimp [D]; omega
  have bound := op1056_finite_support_window j.val (k.val-j.val) (fun i => a (i.castLE j.isLt.le)-1) D size (by omega)
  rw [support_prefix_sum t j k jk a]
  have grow : 2^(k.val-j.val-1)*D+1 ≤ a k := op1056_recursive_tail_growth t a j tail k jk
  omega
