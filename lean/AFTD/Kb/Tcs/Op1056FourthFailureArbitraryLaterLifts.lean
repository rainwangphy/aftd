import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056FourthPrefixTwoLiftObstruction
import AFTD.Kb.Tcs.Op1056SupportProjectionAcrossSuffix
import AFTD.Kb.Tcs.Op1056FourPrefixSupportAfterTwoLifts
import AFTD.Kb.Tcs.Op1056RecursiveTailGrowth
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.SimpleGraphPower

/-!
# op1056_fourth_failure_arbitrary_later_lifts

Topic: combinatorics   Node: ef415a777ae3

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Project every lift after the second using the binomial bound and apply the known two-lift obstruction at six coordinates.

In any ordered complete-graph product of t at least six alphabets at least two, if the fourth alphabet fails its recursive inequality and every later alphabet satisfies its inequality, then power t minus three is not well-covered. Throughout, the recursive inequality at a zero-based position k in a list x means x(k) is at least one plus the sum of x(i)-1 over all i strictly below k. Failure means x(k) is at most that sum.
-/

private theorem fourth_weight_sum (t : ℕ) (j k : Fin t) (jk : j < k) (a : Fin t → ℕ) :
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

theorem op1056_fourth_failure_arbitrary_later_lifts (t : ℕ) (ht : 6 ≤ t) (a : Fin t → ℕ)
    (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a ((3 : Fin 6).castLE ht) ≤ ∑ i∈Finset.Iio ((3 : Fin 6).castLE ht),(a i-1))
    (tail : ∀ k,((3 : Fin 6).castLE ht) < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-3)) := by
  classical
  let b (i : Fin 6) := a (i.castLE ht)
  let j := (3 : Fin 6).castLE ht
  have jv : j.val=3 := rfl
  have mb : Monotone b := fun _ _ h => mono h
  have ha (i : Fin 6) : 2 ≤ b i := lo _
  have sums (i : Fin 6) : (∑ k∈Finset.Iio i,(b k-1))=∑ k∈Finset.Iio (i.castLE ht),(a k-1) := by
    apply Finset.sum_bij (fun k _ => k.castLE ht)
    · exact fun k hk => Finset.mem_Iio.mpr (show k < i from Finset.mem_Iio.mp hk)
    · intro k _ q _ eq; exact Fin.ext (congrArg (fun z : Fin t => z.val) eq)
    · intro k hk; have ki : k.val < i.val := (show k < i.castLE ht from Finset.mem_Iio.mp hk)
      exact ⟨⟨k.val,ki.trans i.isLt⟩,Finset.mem_Iio.mpr (show k.val < i.val from ki),rfl⟩
    · intro k _; rfl
  let A := b 0-1
  let B := b 1-1
  let C := b 2-1
  let D := b 3-1
  have ab : A ≤ B := Nat.sub_le_sub_right (mb (by decide : (0:Fin 6)≤1)) _
  have bc : B ≤ C := Nat.sub_le_sub_right (mb (by decide : (1:Fin 6)≤2)) _
  have cd : C ≤ D := Nat.sub_le_sub_right (mb (by decide : (2:Fin 6)≤3)) _
  have sum3 : (∑ k∈Finset.Iio j,(a k-1))=A+B+C := by
    change (∑ k∈Finset.Iio ((3:Fin 6).castLE ht),(a k-1))=_
    rw [←sums,show Finset.Iio (3:Fin 6)={0,1,2} by decide]
    simp [A,B,C,add_comm,add_left_comm,add_assoc]
  have hh := ha 0; have hb := ha 1; have hc := ha 2; have hd := ha 3
  have f : b 3 ≤ A+B+C := by rw [←sum3]; exact fail
  have grow (i : Fin 6) (h : (3:Fin 6) < i) :
      2^(i.val-3-1)*(A+B+C+D)+1 ≤ b i := by
    have g := op1056_recursive_tail_growth t a j tail (i.castLE ht) (show j < i.castLE ht from h)
    rw [sum3] at g; exact g
  have s4 := grow 4 (by decide)
  have s5 := grow 5 (by decide)
  intro wc
  refine op1056_fourth_prefix_two_lift_obstruction b ha mb f ?_ ?_ ?_
  · change _ ≤ b 4; change 1*(A+B+C+D)+1 ≤ b 4 at s4; dsimp [A,B,C,D] at s4; omega
  · change _ ≤ b 5; change 2*(A+B+C+D)+1 ≤ b 5 at s5; dsimp [A,B,C,D] at s5; omega
  apply op1056_support_projection_across_suffix t 6 3 (by decide) ht a _ wc
  intro k far
  have kj : j < k := by change 3 < k.val; omega
  let s := k.val-3
  have stage : 3 ≤ s := by dsimp [s]; omega
  have ar := op1056_four_prefix_support_after_two_lifts A B C D s ab bc cd stage
  have g := op1056_recursive_tail_growth t a j tail k kj
  rw [sum3] at g
  change 2^(s-1)*(A+B+C+D)+1 ≤ a k at g
  rw [show 3=j.val from rfl,fourth_weight_sum t j k kj a]
  change (∑ i : Fin 3,(s+3-1-i.val).choose s*(a (i.castLE j.isLt.le)-1)) < a k
  have eq : (∑ i : Fin 3,(s+3-1-i.val).choose s*(a (i.castLE j.isLt.le)-1)) =
      (s+2).choose s*A+(s+1)*B+C := by
    simp only [Fin.sum_univ_succ]
    change (s+3-1-0).choose s*A+((s+3-1-1).choose s*B+((s+3-1-2).choose s*C+0))=_
    rw [show s+3-1-0=s+2 by omega,show s+3-1-1=s+1 by omega,show s+3-1-2=s by omega,
      Nat.choose_succ_self_right,Nat.choose_self]
    ring
  rw [eq]; omega
