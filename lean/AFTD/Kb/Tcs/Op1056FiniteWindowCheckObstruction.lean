import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056UnitLocatorPrefixObstruction
import AFTD.Kb.Tcs.Op1056RecursiveTailTagCapacity
import AFTD.Kb.Tcs.Op1056SupportProjectionAcrossSuffix
import AFTD.Kb.Tcs.Op1056RecursiveTailGrowth
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.C

/-!
# op1056_finite_window_check_obstruction

Topic: combinatorics   Node: 57565e69dfab

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Apply the unit-locator code in an initial window, then apply the sphere support estimate at every later coordinate.

Let a be a nondecreasing list of t alphabet sizes each at least two. Let j be a zero-based position with j≥2, a(j)≤sum_{i<j}(a(i)−1), and a(k)≥1+sum_{i<k}(a(i)−1) for every k>j. Write D=sum_{i<j}(a(i)−1)+a(j)−1. Let N and m be natural numbers with j<N and m≥2. Suppose each positive k<N is coprime to m and each a(i) for i<j is at most m. Suppose 2m≤D+1 or N=j+1. Finally assume for every natural s≥1 with j+s≥N that sum_{i<j} binom(s+j−1−i,s)·(a(i)−1) ≤ 2^(s−1)·D. Then power t−j of the Cartesian product of the complete graphs of sizes a is not well-covered.
-/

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

theorem op1056_finite_window_check_obstruction (t : ℕ) (a : Fin t → ℕ) (j : Fin t) (N m : ℕ)
    (hj : 2 ≤ j.val) (ha : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Finset.Iio j,(a i-1))
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k)
    (width : j.val < N) (hm : 2 ≤ m) (unit : ∀ k : ℕ,1 ≤ k → k < N → Nat.Coprime k m)
    (pre : ∀ i,i<j → a i ≤ m)
    (fit : 2*m ≤ (∑ i∈Finset.Iio j,(a i-1))+(a j-1)+1 ∨ N=j.val+1)
    (later : ∀ s : ℕ, 1 ≤ s → N ≤ j.val+s →
      (∑ i : Fin j.val,(s+j.val-1-i.val).choose s*(a (i.castLE j.isLt.le)-1)) ≤
        2^(s-1)*((∑ i∈Finset.Iio j,(a i-1))+(a j-1))) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  intro wc
  let n := min t N
  have nt : n≤t := min_le_left _ _
  let c (i : Fin n) := a (i.castLE nt)
  let h : Fin n := ⟨j.val,lt_min j.isLt (by omega)⟩
  have eqh : h.castLE nt=j := rfl
  have sums (i : Fin n) : (∑ k∈Finset.Iio i,(c k-1))=∑ k∈Finset.Iio (i.castLE nt),(a k-1) := by
    apply Finset.sum_bij (fun k _ => k.castLE nt)
    · exact fun k hk => Finset.mem_Iio.mpr (show k < i from Finset.mem_Iio.mp hk)
    · intro k _ q _ e; exact Fin.ext (congrArg (fun z : Fin t => z.val) e)
    · intro k hk
      have ki : k.val < i.val := (show k < i.castLE nt from Finset.mem_Iio.mp hk)
      exact ⟨⟨k.val,ki.trans i.isLt⟩,Finset.mem_Iio.mpr (show k.val < i.val from ki),rfl⟩
    · intro k _; rfl
  have cf : c h≤∑ i∈Finset.Iio h,(c i-1) := by rw [sums,eqh]; exact fail
  have ctl (i : Fin n) (hi : h < i) : 1+∑ k∈Finset.Iio i,(c k-1) ≤ c i := by
    rw [sums]; exact tail _ (eqh ▸ (show h.castLE nt < i.castLE nt from hi))
  have down : simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs c) (n-h.val)) := by
    apply op1056_support_projection_across_suffix t n j.val (le_min j.isLt.le width.le) nt a _ wc
    intro k kn
    have Nle : N ≤ k.val := by dsimp [n] at kn; have := k.isLt; omega
    have jk : j < k := by change j.val < k.val; omega
    rw [support_prefix_sum t j k jk a]
    have ar := later (k.val-j.val) (by omega) (by omega)
    have grow := op1056_recursive_tail_growth t a j tail k jk
    omega
  apply op1056_unit_locator_prefix_obstruction n c h m (fun i => ha _) (fun _ _ lt => mono lt) hj hm
    (fun k pos lt => unit _ pos (lt.trans_le (min_le_right _ _)))
    (fun i lt => pre _ (eqh ▸ (show i.castLE nt < h.castLE nt from lt))) cf _ down
  rcases fit with fit|endpos
  · apply op1056_recursive_tail_tag_capacity n c h ctl m
    rw [sums,eqh]; exact fit
  · intro i hi
    have hv : h.val=j.val := rfl
    have hlt : h.val < i.val := hi
    have ilt := i.isLt
    have lim : n ≤ N := min_le_right _ _
    omega
