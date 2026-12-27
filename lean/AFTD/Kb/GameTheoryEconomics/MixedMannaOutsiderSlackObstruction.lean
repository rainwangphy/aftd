import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative

/-!
# mixed_manna_outsider_slack_obstruction

Topic: fair_division   Node: 88edd284f475

Provenance: original. Related work: OP-13, arXiv:1807.10684. Experiments 81317 and 81318. A tight agent cannot always be chosen by prohibiting every failure it sources with an outside agent strictly above threshold.

There exist three signed additive real valuations on six items (weak goods 0,1,5 and weak chores 2,3,4), thresholds q and complete allocations A,B,C with EF1 failures in the respective directions 0 to 2, 2 to 1, and 1 to 0. Every failure persists after any one deletion from the two bundles. In A,B,C the failing source and outside agent meet their thresholds, and in A the outside agent strictly exceeds its threshold. In any allocation with a failure, at least one agent other than its target is at or below threshold. In every allocation meeting all thresholds and strictly beating the threshold for agent 0, agent 2 is at most at threshold and agent 1 gets at most its own utility in C.
-/

namespace MannaSlack
open Finset MixedManna MannaSplit
def u : Fin 3 → Fin 6 → ℤ :=
  ![![0,0,-9,-6,-40,3], ![6,10,-19,-3,-2,0], ![44,44,-89,-28,-5,1]]
def levels : Fin 3 → ℤ := ![-6,-6,0]
def utility (a : Fin 6 → Fin 3) (i : Fin 3) : ℤ :=
  ∑ g ∈ allocation_bundle a i, u i g
def violation (a : Fin 6 → Fin 3) (i j : Fin 3) : Prop :=
  utility a i < ∑ g ∈ allocation_bundle a j, u i g ∧
    ∀ x ∈ allocation_bundle a i ∪ allocation_bundle a j,
      (∑ y ∈ (allocation_bundle a i).erase x, u i y) <
      ∑ y ∈ (allocation_bundle a j).erase x, u i y
noncomputable def v (i : Fin 3) (x : Fin 6) : ℝ := u i x
noncomputable def q (i : Fin 3) : ℝ := levels i

theorem castU (a : Fin 6 → Fin 3) (i : Fin 3) :
    value v a i i = (utility a i : ℝ) := by
  simp only [value,v,utility,Int.cast_sum]

theorem lift (a : Fin 6 → Fin 3) (i j : Fin 3) :
    violation a i j ↔ fails v a i j := by
  simp only [violation,utility,fails,value,v,← Int.cast_sum,Int.cast_lt]

set_option maxRecDepth 14000
set_option maxHeartbeats 3600000

theorem limits : ∀ a b c d e f : Fin 3, let X : Fin 6 → Fin 3 := ![a,b,c,d,e,f];
    levels 0 < utility X 0 → levels 1 ≤ utility X 1 → levels 2 ≤ utility X 2 →
      utility X 2 ≤ levels 2 ∧ utility X 1 ≤ utility ![2,2,2,1,1,2] 1 := by
  decide +kernel

theorem projected : ∀ a b c d e f j : Fin 3,
    (∀ l, l ≠ j → levels l < utility ![a,b,c,d,e,f] l) →
      ∀ i, ¬ violation ![a,b,c,d,e,f] i j := by
  unfold violation
  decide +kernel

theorem boundary : ∀ a i j, fails v a i j →
    ¬ ∀ l, l ≠ j → q l < value v a l l := by
  intro a i j f p
  have ea : ![a 0,a 1,a 2,a 3,a 4,a 5] = a := by funext l; fin_cases l <;> rfl
  have h := projected (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) j
  rw [ea] at h
  apply h _ i ((lift _ _ _).mpr f)
  intro l ne
  simpa only [castU,q,Int.cast_lt] using p l ne

end MannaSlack
open MixedManna MannaSplit

theorem mixed_manna_outsider_slack_obstruction :
    ∃ (v : Fin 3 → Fin 6 → ℝ) (q : Fin 3 → ℝ) (A B C : Fin 6 → Fin 3),
      (∀ (i : Fin 3) (x : Fin 6), if x.val < 2 ∨ x.val = 5 then 0 ≤ v i x else v i x ≤ 0) ∧
      MannaSplit.fails v A 0 2 ∧ q 0 ≤ MixedManna.value v A 0 0 ∧ q 1 < MixedManna.value v A 1 1 ∧
      MannaSplit.fails v B 2 1 ∧ q 2 ≤ MixedManna.value v B 2 2 ∧ q 0 ≤ MixedManna.value v B 0 0 ∧
      MannaSplit.fails v C 1 0 ∧ q 1 ≤ MixedManna.value v C 1 1 ∧ q 2 ≤ MixedManna.value v C 2 2 ∧
      (∀ X i j, MannaSplit.fails v X i j → ¬ ∀ l, l ≠ j → q l < MixedManna.value v X l l) ∧
      (∀ X, q 0 < MixedManna.value v X 0 0 → q 1 ≤ MixedManna.value v X 1 1 →
        q 2 ≤ MixedManna.value v X 2 2 → MixedManna.value v X 2 2 ≤ q 2 ∧
          MixedManna.value v X 1 1 ≤ MixedManna.value v C 1 1) := by
  refine ⟨MannaSlack.v,MannaSlack.q,![1,1,1,0,1,2],![1,1,0,1,1,0],![2,2,2,1,1,2],?_,
    (MannaSlack.lift _ _ _).mp ?_,?_,?_,(MannaSlack.lift _ _ _).mp ?_,?_,?_,
    (MannaSlack.lift _ _ _).mp ?_,?_,?_,MannaSlack.boundary,?_⟩
  · intro i x
    fin_cases i <;> fin_cases x <;> norm_num [MannaSlack.v,MannaSlack.u]
  rotate_left 9
  · intro X
    have ea : ![X 0,X 1,X 2,X 3,X 4,X 5] = X := by funext l; fin_cases l <;> rfl
    have h := MannaSlack.limits (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)
    rw [ea] at h
    simpa only [MannaSlack.castU,MannaSlack.q,Int.cast_lt,Int.cast_le] using h
  all_goals first
    | unfold MannaSlack.violation; decide +kernel
    | simp only [MannaSlack.castU,MannaSlack.q,Int.cast_le,Int.cast_lt]; decide +kernel
